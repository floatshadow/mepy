#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <cstring>
#include <random>
#include <string>
#include <string_view>

using namespace simd;
using namespace simd::ch12;

namespace {
struct Scan {
  std::vector<std::size_t> out;
  JsonState state;
};

// 按 cuts（单调不减）切分 input，依次调用 fn。
Scan scan(StructuralFn *fn, Bytes input, std::initializer_list<std::size_t> cuts = {}) {
  Scan r;
  std::size_t from = 0;
  for (const std::size_t cut : cuts) {
    fn(input.subspan(from, cut - from), r.state, r.out);
    from = cut;
  }
  fn(input.subspan(from), r.state, r.out);
  return r;
}

void expect_same(const Scan &got, const Scan &want, std::string_view what) {
  EXPECT_EQ(got.out, want.out) << what;
  EXPECT_EQ(got.state.in_string, want.state.in_string) << what;
  EXPECT_EQ(got.state.odd_backslashes, want.state.odd_backslashes) << what;
  EXPECT_EQ(got.state.offset, want.state.offset) << what;
}

// 结构标点、引号、反斜杠各占一部分，其余是空白、字母、数字和随机字节。
std::vector<std::uint8_t> json_like(std::size_t n, std::uint32_t seed, unsigned backslash_weight) {
  static constexpr char common[] = "{}[]:,\"  \nab1";
  std::mt19937 rng(seed);
  std::vector<std::uint8_t> v(n);
  for (auto &x : v) {
    const std::uint32_t r = rng() % 100;
    if (r < backslash_weight) {
      x = '\\';
    } else if (r < 90) {
      x = static_cast<std::uint8_t>(common[rng() % (sizeof(common) - 1)]);
    } else {
      x = static_cast<std::uint8_t>(rng());
    }
  }
  return v;
}
} // namespace

// 每个例子的期望值都是手算的。这些例子先用来检查标量参考本身。
TEST(Ch12, StructuralHandExamples) {
  struct Case {
    std::string_view input;
    std::vector<std::size_t> positions;
    bool in_string;
    bool odd;
  };
  const Case cases[] = {
      {R"([",",0])", {0, 4, 6}, false, false},
      {R"(["\",",1])", {0, 6, 8}, false, false},      // 1 个反斜杠：引号被转义
      {R"(["\\",1])", {0, 5, 7}, false, false},       // 2 个：引号有效
      {R"(["\\\",",1])", {0, 8, 10}, false, false},   // 3 个：引号被转义
      {R"({"a,b)", {0}, true, false},                  // 未闭合引号
      {R"("a\)", {}, true, true},                      // 以反斜杠结束
      {R"(\",)", {2}, false, false},                   // 字符串外的反斜杠同样转义引号
      {R"("a,b,\\\\"],"a,")", {10, 11}, false, false}, // 12.5 节的两块例子
      {R"({"a,\"":[1,"]"]})", {0, 7, 8, 10, 14, 15}, false, false}, // 12.3 节的例子
      {"", {}, false, false},
  };
  for (const auto &impl : structural_positions_impls()) {
    for (const auto &c : cases) {
      const Bytes in = bytes(c.input);
      for (std::size_t cut = 0; cut <= in.size(); ++cut) {
        const Scan r = scan(impl.fn, in, {cut});
        EXPECT_EQ(r.out, c.positions) << impl.name << " " << c.input << " cut=" << cut;
        EXPECT_EQ(r.state.in_string, c.in_string) << impl.name << " " << c.input;
        EXPECT_EQ(r.state.odd_backslashes, c.odd) << impl.name << " " << c.input;
        EXPECT_EQ(r.state.offset, in.size()) << impl.name << " " << c.input;
      }
    }
  }
}

// 12.5 节两张表的 escaped 行与块末奇偶性。width 小于 64 时函数读 bit width 得到块末奇偶性。
TEST(Ch12, EscapeBitmapHandExamples) {
  const auto bitmap = [](std::string_view s, char c) {
    std::uint64_t m = 0;
    for (std::size_t i = 0; i < s.size(); ++i) {
      m |= std::uint64_t{s[i] == c} << i;
    }
    return m;
  };
  const auto bits = [](std::initializer_list<unsigned> positions) {
    std::uint64_t m = 0;
    for (const unsigned i : positions) {
      m |= std::uint64_t{1} << i;
    }
    return m;
  };
  // 16 位的表：引号在 1、5、9、12，只有位置 5 的引号有效。
  const std::string_view sixteen = R"(\"a\\"\\\"a\"a\\)";
  bool odd = false;
  EXPECT_EQ(escaped_bitpar(bitmap(sixteen, '\\'), 16, odd), bits({1, 9, 12}));
  EXPECT_FALSE(odd); // 末尾的 run 14..15 长度为 2
  EXPECT_EQ(bitmap(sixteen, '"') & ~bits({1, 9, 12}), bits({5}));
  // 两个 8 位块：第一块末尾 3 个反斜杠，第二块开头 1 个。
  odd = false;
  EXPECT_EQ(escaped_bitpar(bitmap(R"("a,b,\\\)", '\\'), 8, odd), 0u);
  EXPECT_TRUE(odd);
  EXPECT_EQ(escaped_bitpar(bitmap(R"(\"],"a,")", '\\'), 8, odd), 0u);
  EXPECT_FALSE(odd);
}

// escaped_serial 与定义对照，escaped_bitpar 与 escaped_serial 对照。
// 16 位反斜杠图样放在 bit 0..15 与 bit 48..63，后者覆盖延伸到 bit 63 的 run 与溢出。
TEST(Ch12, EscapeBitmapsExhaustive16) {
  const auto by_definition = [](std::uint64_t b, unsigned width, bool odd) {
    std::uint64_t e = 0;
    unsigned run = odd ? 1 : 0; // 只关心奇偶性，块前的 run 记作长度 1 或 0
    for (unsigned i = 0; i < width; ++i) {
      e |= std::uint64_t{run % 2 == 1} << i;
      run = ((b >> i) & 1) ? run + 1 : 0;
    }
    return std::pair{e, run % 2 == 1};
  };
  for (std::uint64_t pattern = 0; pattern < (1u << 16); ++pattern) {
    for (const unsigned shift : {0u, 48u}) {
      for (const bool carry : {false, true}) {
        for (const unsigned width : {16u, 64u}) {
          if (shift + 16 > width) {
            continue;
          }
          const std::uint64_t b = pattern << shift;
          const auto [e, odd_out] = by_definition(b, width, carry);
          bool odd_serial = carry, odd_bitpar = carry;
          ASSERT_EQ(escaped_serial(b, width, odd_serial), e) << pattern << " " << shift;
          ASSERT_EQ(odd_serial, odd_out) << pattern << " " << shift;
          ASSERT_EQ(escaped_bitpar(b, width, odd_bitpar), e & ~b) << pattern << " " << shift;
          ASSERT_EQ(odd_bitpar, odd_out) << pattern << " " << shift;
        }
      }
    }
  }
  std::mt19937_64 rng(0x51ad);
  for (int t = 0; t < 20000; ++t) {
    const unsigned width = 1 + static_cast<unsigned>(rng() % 64);
    std::uint64_t b = rng() | rng(); // 约 3/4 的位是反斜杠，长 run 常见
    if (width < 64) {
      b &= (std::uint64_t{1} << width) - 1;
    }
    const bool carry = (rng() & 1) != 0;
    bool odd_serial = carry, odd_bitpar = carry;
    const std::uint64_t e = escaped_serial(b, width, odd_serial);
    ASSERT_EQ(escaped_bitpar(b, width, odd_bitpar), e & ~b) << b << " width=" << width;
    ASSERT_EQ(odd_bitpar, odd_serial) << b << " width=" << width;
  }
}

// 字母表 { '"', '\\', ',', 'a' } 上长度 0..8 的全部 87381 个串。每个串整体处理一次并检查
// 全部二段切分，再放在偏移 60 处（跨过 64 字节的块边界）整体处理一次。
TEST(Ch12, ExhaustiveShortStrings) {
  constexpr char alphabet[] = {'"', '\\', ',', 'a'};
  const auto impls = structural_positions_impls();
  std::vector<std::uint8_t> s, shifted;
  for (unsigned len = 0; len <= 8; ++len) {
    for (std::uint32_t code = 0; code < (1u << (2 * len)); ++code) {
      s.resize(len);
      for (unsigned i = 0; i < len; ++i) {
        s[i] = static_cast<std::uint8_t>(alphabet[(code >> (2 * i)) & 3]);
      }
      shifted.assign(60, 'a');
      shifted.insert(shifted.end(), s.begin(), s.end());
      const Scan want = scan(structural_positions_scalar, s);
      const Scan want_shifted = scan(structural_positions_scalar, shifted);
      for (const auto &impl : impls) {
        if (impl.fn == structural_positions_scalar) {
          continue;
        }
        expect_same(scan(impl.fn, s), want, impl.name);
        expect_same(scan(impl.fn, shifted), want_shifted, impl.name);
        for (std::size_t cut = 0; cut <= len; ++cut) {
          expect_same(scan(impl.fn, s, {cut}), want, impl.name);
        }
        if (::testing::Test::HasFailure()) {
          FAIL() << impl.name << " 串 = " << std::string(s.begin(), s.end());
        }
      }
    }
  }
}

// 长度 1..140 的反斜杠 run 从第二块末尾之前 0..64 个位置开始，run 之后是引号与标点。
// 进入 run 时分别位于字符串外与字符串内。140 > 2 * 64，最长的 run 跨过三个块。
TEST(Ch12, BackslashRunsAcrossBlocks) {
  const auto impls = structural_positions_impls();
  for (const bool inside : {false, true}) {
    for (std::size_t d = 0; d <= 64; ++d) {
      for (std::size_t len = 1; len <= 140; ++len) {
        std::vector<std::uint8_t> in(128 - d, 'a');
        in[0] = inside ? '"' : '[';
        in.insert(in.end(), len, '\\');
        for (const char c : std::string_view(R"(",:"a",]})")) {
          in.push_back(static_cast<std::uint8_t>(c));
        }
        const Scan want = scan(structural_positions_scalar, in);
        for (const auto &impl : impls) {
          expect_same(scan(impl.fn, in), want, impl.name);
          // 一刀切在 run 中间，一刀切在 run 之后的引号之前。
          expect_same(scan(impl.fn, in, {128 - d + len / 2, 128 - d + len}), want, impl.name);
          if (::testing::Test::HasFailure()) {
            FAIL() << impl.name << " inside=" << inside << " d=" << d << " len=" << len;
          }
        }
      }
    }
  }
}

// 长输入随机切成 1..200 字节的 chunk，每个 chunk 再被各实现处理。
TEST(Ch12, RandomChunks) {
  for (std::uint32_t seed = 0; seed < 20; ++seed) {
    const unsigned backslash_weight = seed % 2 == 0 ? 2 : 30; // 转义稀疏与密集
    const auto in = json_like(20000, seed, backslash_weight);
    const Scan want = scan(structural_positions_scalar, in);
    for (const auto &impl : structural_positions_impls()) {
      std::mt19937 rng(seed + 1000);
      Scan got;
      for (std::size_t from = 0; from < in.size();) {
        const std::size_t len = std::min<std::size_t>(1 + rng() % 200, in.size() - from);
        impl.fn(Bytes(in).subspan(from, len), got.state, got.out);
        from += len;
      }
      expect_same(got, want, impl.name);
    }
  }
}

// 原生实现只对完整的 64 字节块做整块 load，尾部先复制到局部块。
// 把 chunk 放在保护页之前，越过末尾一个字节就会触发 SIGSEGV。
TEST(Ch12, GuardPage) {
  test::GuardedBuffer guard;
  const auto data = json_like(200, 7, 10);
  for (const auto &impl : structural_positions_impls()) {
    for (std::size_t n = 0; n <= 130; ++n) {
      std::uint8_t *p = guard.tail(n);
      std::memcpy(p, data.data(), n);
      const Bytes in(p, n);
      expect_same(scan(impl.fn, in), scan(structural_positions_scalar, Bytes(data.data(), n)),
                  impl.name);
    }
  }
}

// ---- CSV ----
namespace {
struct Csv {
  std::string text;
  std::vector<Field> fields;
};

// 随机生成符合方言的 CSV，同时记录每个字段的期望范围。
Csv random_csv(std::uint32_t seed) {
  std::mt19937 rng(seed);
  Csv csv;
  const std::size_t rows = 1 + rng() % 30;
  for (std::size_t row = 0; row < rows; ++row) {
    const std::size_t columns = 1 + rng() % 5;
    bool single_empty = false;
    for (std::size_t column = 0; column < columns; ++column) {
      if (column > 0) {
        csv.text += ',';
      }
      const std::size_t len = rng() % 6;
      if (rng() % 2 == 0) {
        const std::size_t start = csv.text.size();
        for (std::size_t k = 0; k < len; ++k) {
          csv.text += "ab1 "[rng() % 4];
        }
        csv.fields.push_back({start, len, row, column});
        single_empty = columns == 1 && len == 0;
      } else {
        csv.text += '"';
        const std::size_t start = csv.text.size();
        for (std::size_t k = 0; k < len; ++k) {
          const char c = "a,\n\r\""[rng() % 5];
          csv.text += c == '"' ? std::string("\"\"") : std::string(1, c);
        }
        csv.fields.push_back({start, csv.text.size() - start, row, column});
        csv.text += '"';
      }
    }
    // 最后一行可以没有行尾，除非它是唯一一个空字段（那样什么也没写出）。
    if (row + 1 < rows || single_empty || rng() % 2 == 0) {
      csv.text += rng() % 2 == 0 ? "\n" : "\r\n";
    }
  }
  return csv;
}

// 由字段边界推出分隔位置：引号字段跳过闭引号，CRLF 跳过 CR，到达末尾时没有分隔符。
std::vector<std::size_t> separators_from_fields(std::string_view text,
                                                const std::vector<Field> &fields) {
  std::vector<std::size_t> out;
  for (const Field &f : fields) {
    std::size_t p = f.offset + f.length;
    if (f.offset > 0 && text[f.offset - 1] == '"') {
      ++p;
    }
    if (p < text.size() && text[p] == '\r') {
      ++p;
    }
    if (p < text.size()) {
      out.push_back(p);
    }
  }
  return out;
}
} // namespace

TEST(Ch12, CsvHandExamples) {
  using F = std::vector<Field>;
  EXPECT_EQ(csv_fields_scalar(bytes("")), F{});
  EXPECT_EQ(csv_fields_scalar(bytes("\n")), (F{{0, 0, 0, 0}})); // 空行是一个空字段
  EXPECT_EQ(csv_fields_scalar(bytes("a,")), (F{{0, 1, 0, 0}, {2, 0, 0, 1}}));
  EXPECT_EQ(csv_fields_scalar(bytes("a\r\n")), (F{{0, 1, 0, 0}}));
  // 引号内的逗号、LF 与 ""，空行，最后一行没有行尾。
  EXPECT_EQ(csv_fields_scalar(bytes("a,\"b,\"\"c\n\"\r\n\n,x")),
            (F{{0, 1, 0, 0}, {3, 6, 0, 1}, {12, 0, 1, 0}, {13, 0, 2, 0}, {14, 1, 2, 1}}));
  // CRLF 跨过 64 字节的块边界：CR 在位置 63，LF 在位置 64。
  const std::string crlf = std::string(63, 'a') + "\r\nb";
  EXPECT_EQ(csv_fields_scalar(bytes(crlf)), (F{{0, 63, 0, 0}, {65, 1, 1, 0}}));
}

TEST(Ch12, CsvErrors) {
  const std::pair<std::string_view, std::size_t> cases[] = {
      {"a\"b", 1},   // 未加引号的字段中出现引号
      {"\"a\"b", 3}, // 闭引号之后是普通字节
      {"\"abc", 4},  // 引号字段没有闭合
      {"a\rb", 2},   // CR 之后不是 LF
      {"a\r", 2},    // 输入以 CR 结束
  };
  for (const auto &[input, offset] : cases) {
    try {
      csv_fields_scalar(bytes(input));
      ADD_FAILURE() << "应当拒绝 " << input;
    } catch (const CsvError &e) {
      EXPECT_EQ(e.offset, offset) << input;
    }
  }
}

TEST(Ch12, CsvRandom) {
  for (std::uint32_t seed = 0; seed < 500; ++seed) {
    const Csv csv = random_csv(seed);
    EXPECT_EQ(csv_fields_scalar(bytes(csv.text)), csv.fields) << "seed=" << seed;
  }
}

// ---- 练习 ----
TEST(Ch12Exercise, CsvQuoteMask) {
  test::exercise([] {
    // "" 横跨块边界：第一个引号在位置 63，第二个在位置 64。
    const std::string straddle = "\"" + std::string(62, 'a') + "\"\"\",b\r\nc";
    std::vector<std::string> inputs = {straddle, "a,\"b,\"\"c\n\"\r\n\n,x"};
    for (std::uint32_t seed = 0; seed < 300; ++seed) {
      inputs.push_back(random_csv(seed).text);
    }
    for (const auto &impl : csv_separators_impls()) {
      for (const auto &text : inputs) {
        const auto want = separators_from_fields(text, csv_fields_scalar(bytes(text)));
        EXPECT_EQ(impl.fn(bytes(text)), want) << impl.name << " " << text;
      }
    }
  });
}

TEST(Ch12Exercise, TokenStarts) {
  test::exercise([] {
    using V = std::vector<std::size_t>;
    EXPECT_EQ(token_starts_scalar(bytes("[12 a]")), (V{0, 1, 4, 5}));
    EXPECT_EQ(token_starts_scalar(bytes(R"({"k": true})")), (V{0, 1, 4, 6, 10}));
    EXPECT_EQ(token_starts_scalar(bytes(R"("a"x)")), (V{0, 3}));
    EXPECT_EQ(token_starts_scalar(bytes(R"("a""b")")), (V{0, 3}));
    EXPECT_EQ(token_starts_scalar(bytes(R"([1"a"])")), (V{0, 1, 2, 5})); // 开引号紧跟 atom
    EXPECT_EQ(token_starts_scalar(bytes(R"(["\"", 1])")), (V{0, 1, 5, 7, 8}));
    for (const auto &impl : token_starts_impls()) {
      for (std::uint32_t seed = 0; seed < 20; ++seed) {
        const auto in = json_like(3000 + seed, seed, seed % 2 == 0 ? 2 : 30);
        EXPECT_EQ(impl.fn(in), token_starts_scalar(in)) << impl.name << " seed=" << seed;
      }
    }
  });
}
