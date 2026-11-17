#include "kernels.hpp"
#include "simd/testing.hpp"
#include <algorithm>
#include <ostream>
#include <random>
#include <string>

using namespace simd;
using namespace simd::ch11;

namespace simd::ch11 {
// gtest 打印失败的 token 时使用。
std::ostream &operator<<(std::ostream &os, const Token &t) {
  static constexpr const char *names[] = {"identifier", "integer", "symbol", "string"};
  return os << names[static_cast<int>(t.kind)] << "@" << t.offset << "+" << t.length;
}
} // namespace simd::ch11

namespace {
std::vector<std::uint8_t> to_bytes(const std::string &s) { return {s.begin(), s.end()}; }

// 一次运行的结果：token 序列，或错误位置与消息。
struct Outcome {
  std::vector<Token> tokens;
  bool error = false;
  std::size_t offset = 0;
  std::string what;
  bool operator==(const Outcome &) const = default;
};

std::ostream &operator<<(std::ostream &os, const Outcome &o) {
  if (o.error) {
    return os << "error " << o.what;
  }
  os << o.tokens.size() << " tokens:";
  for (const Token &t : o.tokens) {
    os << ' ' << t;
  }
  return os;
}

template <class F> Outcome run(F &&f) {
  try {
    return {f(), false, 0, {}};
  } catch (const LexError &e) {
    return {{}, true, e.offset(), e.what()};
  }
}

// 生成合法程序，同时记下生成器认为应有的 token，作为 tokenize_scalar 的独立参照。
struct Program {
  std::vector<std::uint8_t> bytes;
  std::vector<Token> tokens;
};

Program random_program(std::uint32_t seed, std::size_t pieces, std::uint32_t max_len) {
  std::mt19937 rng(seed);
  auto below = [&](std::uint32_t k) { return static_cast<std::uint32_t>(rng() % k); };
  static constexpr char start_chars[] = "abcxyzABCXYZ_";
  static constexpr char cont_chars[] = "abzAZ_09";
  static constexpr char spaces[] = " \t\n\r";
  Program p;
  auto &b = p.bytes;
  bool need_space = false; // 上一个 token 是 identifier 或 integer，紧跟字母或数字会改变含义
  for (std::size_t k = 0; k < pieces; ++k) {
    const std::uint32_t kind = below(6);
    if (need_space && kind <= 1) {
      b.push_back(' ');
    }
    const std::size_t start = b.size();
    const std::uint32_t len = 1 + below(max_len);
    switch (kind) {
    case 0:
      b.push_back(static_cast<std::uint8_t>(start_chars[below(sizeof(start_chars) - 1)]));
      for (std::uint32_t j = 1; j < len; ++j) {
        b.push_back(static_cast<std::uint8_t>(cont_chars[below(sizeof(cont_chars) - 1)]));
      }
      p.tokens.push_back({Kind::identifier, start, b.size() - start});
      break;
    case 1:
      for (std::uint32_t j = 0; j < len; ++j) {
        b.push_back(static_cast<std::uint8_t>('0' + below(10)));
      }
      p.tokens.push_back({Kind::integer, start, b.size() - start});
      break;
    case 2:
      b.push_back(static_cast<std::uint8_t>("(),;"[below(4)]));
      p.tokens.push_back({Kind::symbol, start, 1});
      break;
    case 3:
      // 内容混合字母、反斜杠加任意字节（含引号、反斜杠）、引号与反斜杠以外的任意字节。
      b.push_back('"');
      for (std::uint32_t j = 0; j < len; ++j) {
        const std::uint32_t r = below(8);
        if (r == 0) {
          b.push_back('\\');
          b.push_back(static_cast<std::uint8_t>(rng()));
        } else if (r == 1) {
          std::uint8_t x = static_cast<std::uint8_t>(rng());
          b.push_back(x == '"' || x == '\\' ? 'q' : x);
        } else {
          b.push_back(static_cast<std::uint8_t>('a' + below(26)));
        }
      }
      b.push_back('"');
      p.tokens.push_back({Kind::string, start, b.size() - start});
      break;
    case 4:
      b.push_back('/');
      b.push_back('/');
      for (std::uint32_t j = 0; j < len; ++j) {
        const std::uint8_t x = static_cast<std::uint8_t>(rng());
        b.push_back(x == '\n' ? '/' : x);
      }
      b.push_back('\n');
      break;
    default:
      for (std::uint32_t j = 0; j < 1 + len % 3; ++j) {
        b.push_back(static_cast<std::uint8_t>(spaces[below(4)]));
      }
      break;
    }
    need_space = kind <= 1;
  }
  if (below(2) == 0) {
    // 文件以没有 LF 的注释结束。
    for (const char c : std::string(" //end")) {
      b.push_back(static_cast<std::uint8_t>(c));
    }
  }
  return p;
}

// 改坏一个合法程序：改写一个字节、截断，或插入 / 与引号。
std::vector<std::uint8_t> mutate(std::vector<std::uint8_t> b, std::uint32_t seed) {
  std::mt19937 rng(seed);
  if (b.empty()) {
    return b;
  }
  const std::size_t pos = rng() % b.size();
  switch (rng() % 3) {
  case 0:
    b[pos] = static_cast<std::uint8_t>(rng());
    break;
  case 1:
    b.resize(pos);
    break;
  default:
    b.insert(b.begin() + static_cast<std::ptrdiff_t>(pos), (rng() & 1) ? '/' : '"');
    break;
  }
  return b;
}

// 各类边界输入，字符串字面量中的 \\ 与 \" 是 C++ 转义。
std::vector<std::string> special_inputs() {
  std::vector<std::string> v = {
      "",
      " \t\r\n",
      "\"\"",
      "\"\\\\\\\"\\\\\\\"\"",       // "\\\"\\\""
      "\"\\\\\\\\\\\\\\\\\"",       // "\\\\\\\\"
      "a(1,b;c)d\"e\"f",            // 每个 token 只有一个字符
      "x // end",                   // 注释在 EOF 结束，没有 LF
      "x //",                       // 空注释在 EOF 结束
      "//\n//\n\n",
      "abc 42;",
      "f(x1, \"a\\\"b\") // c\n",
      "\"line1\nline2\t\x01\xff\"", // 字符串中的 LF、控制字符与非 ASCII
      "// \xc3\xa9 \"\\ \n_",       // 注释中的非 ASCII、引号与反斜杠
  };
  v.push_back(std::string(300, 'a'));
  v.push_back("_" + std::string(250, '9') + " 1");
  v.push_back("\"" + std::string(500, 'x') + "\"");
  // 从开引号之后算起，反斜杠是第一个 64 字节块的最后一个字节，被转义的引号是下一块的首字节。
  v.push_back("\"" + std::string(63, 'x') + "\\\"" + std::string(70, 'y') + "\"");
  v.push_back("\"" + std::string(63, 'x') + "\\\\\"");
  v.push_back("// " + std::string(400, '#') + "\nz");
  std::string escapes = "\"";
  for (int k = 0; k < 100; ++k) {
    escapes += "\\\"\\\\";
  }
  v.push_back(escapes + "\"");
  return v;
}

// 每种跳跃函数的普通字节，用来填充测试缓冲。
struct SkipCase {
  const char *name;
  SkipFn *Skippers::*member;
  bool (*is_event)(std::uint8_t);
};

bool ident_event(std::uint8_t x) { return !is_ident_continue(x); }
bool string_event(std::uint8_t x) { return x == '"' || x == '\\'; }
bool line_event(std::uint8_t x) { return x == '\n'; }

const SkipCase skip_cases[] = {
    {"ident", &Skippers::ident, ident_event},
    {"string", &Skippers::string, string_event},
    {"line", &Skippers::line, line_event},
};

// 长度为 n、不含事件字节的缓冲。
void fill_ordinary(std::uint8_t *p, std::size_t n, bool (*is_event)(std::uint8_t),
                   std::uint32_t seed) {
  std::mt19937 rng(seed);
  for (std::size_t i = 0; i < n; ++i) {
    std::uint8_t x;
    do {
      // 一半取 [A-Za-z0-9_]，一半取任意字节，使三种跳跃函数都见到多种普通字节。
      x = (rng() & 1) ? static_cast<std::uint8_t>("aZ_09mQ"[rng() % 7])
                      : static_cast<std::uint8_t>(rng());
    } while (is_event(x));
    p[i] = x;
  }
}
} // namespace

TEST(Ch11, HandExamples) {
  const auto a = to_bytes("abc 42;");
  const std::vector<Token> ta = {
      {Kind::identifier, 0, 3}, {Kind::integer, 4, 2}, {Kind::symbol, 6, 1}};
  EXPECT_EQ(tokenize_scalar(a), ta);
  // f ( x 1 , _ " a \ " b " ) _ / / _ c LF，位置 0..18。
  const auto b = to_bytes("f(x1, \"a\\\"b\") // c\n");
  const std::vector<Token> tb = {{Kind::identifier, 0, 1}, {Kind::symbol, 1, 1},
                                 {Kind::identifier, 2, 2}, {Kind::symbol, 4, 1},
                                 {Kind::string, 6, 6},     {Kind::symbol, 12, 1}};
  EXPECT_EQ(tokenize_scalar(b), tb);
  for (const auto &impl : skippers_impls()) {
    EXPECT_EQ(tokenize_fast(a, impl.skip), ta) << impl.name;
    EXPECT_EQ(tokenize_fast(b, impl.skip), tb) << impl.name;
  }
  EXPECT_EQ(tokenize_fast(b), tb);
}

TEST(Ch11, Errors) {
  const std::pair<std::string, std::size_t> cases[] = {
      {"\"abc", 0},   // 未闭合的字符串：开引号的位置
      {"x \"a\\", 2}, // 反斜杠是最后一个字节
      {"a @", 2},     // 非法字节
      {"x = 1", 2},
      {"\xc3\xa9", 0}, // 字符串外的非 ASCII
      {"a / b", 2},    // 单独的 /
      {"/", 0},        // / 在 EOF
      {"12ab", 2},     // 整数后紧跟字母：字母的位置
      {"0x1F", 1},
      {"ab12 3_", 6},
      {std::string(100, ' ') + "@", 100},
      {std::string(70, 'a') + "\"" + std::string(200, 'b'), 70},
  };
  for (const auto &[text, offset] : cases) {
    const auto in = to_bytes(text);
    const Outcome expected = run([&] { return tokenize_scalar(in); });
    EXPECT_TRUE(expected.error) << text;
    EXPECT_EQ(expected.offset, offset) << text;
    EXPECT_NE(expected.what.find(std::to_string(offset)), std::string::npos) << expected.what;
    for (const auto &impl : skippers_impls()) {
      EXPECT_EQ(run([&] { return tokenize_fast(in, impl.skip); }), expected)
          << impl.name << " " << text;
    }
  }
}

TEST(Ch11, IdentTableExamples) {
  // 11.4 节手算的三个字节：'_' 与 'Z' 在类中，'@' 不在。
  EXPECT_TRUE(ch04::lookup(ident_tables, '_'));
  EXPECT_TRUE(ch04::lookup(ident_tables, 'Z'));
  EXPECT_FALSE(ch04::lookup(ident_tables, '@'));
}

TEST(Ch11, SkipHandExamples) {
  // 11.1 与 11.4 节手算的例子，每组跳跃函数都要给出相同的位置。
  // 后面补 64 个普通字节，使事件落在 SIMD 整块中，不只由标量尾部处理。
  const std::string pad(64, 'z');
  const auto ab_quote = to_bytes("ab\"c" + pad);
  const auto ident = to_bytes("abc_9+1" + pad);
  const auto mixed = to_bytes("a\"b\\c\"de" + pad); // a " b \ c " d e z z ...
  const auto hello = to_bytes("\"hello, world\"" + pad);
  auto far = to_bytes(std::string(100, 'x'));
  far[70] = '"';
  for (const auto &impl : skippers_impls()) {
    EXPECT_EQ(impl.skip.string(ab_quote, 0), 2u) << impl.name;
    EXPECT_EQ(impl.skip.ident(ident, 1), 5u) << impl.name;
    EXPECT_EQ(impl.skip.string(mixed, 0), 1u) << impl.name; // 引号
    EXPECT_EQ(impl.skip.string(mixed, 2), 3u) << impl.name; // 反斜杠
    EXPECT_EQ(impl.skip.string(mixed, 4), 5u) << impl.name;
    EXPECT_EQ(impl.skip.string(mixed, 6), mixed.size()) << impl.name; // 没有事件
    // String 状态下逗号与空格是普通字符，Identifier 的事件集合却在逗号处停下。
    EXPECT_EQ(impl.skip.string(hello, 1), 13u) << impl.name;
    EXPECT_EQ(impl.skip.ident(hello, 1), 6u) << impl.name;
    EXPECT_EQ(impl.skip.string(far, 0), 70u) << impl.name; // 第二个 64 字节块的 bit 6
  }
}

TEST(Ch11, SkipFunctionsMatchScalar) {
  constexpr std::size_t n = 200;
  // 事件位于 16 字节块与 64 字节块的边界前后。
  const std::size_t event_positions[] = {0,  1,  15,  16,  17,  31,  32,  33, 47,
                                         48, 49, 63,  64,  65,  127, 128, 129, 199};
  for (const auto &impl : skippers_impls()) {
    for (const SkipCase &c : skip_cases) {
      SkipFn *fn = impl.skip.*c.member;
      SkipFn *ref = Skippers{skip_ident_scalar, skip_string_scalar, skip_line_scalar}.*c.member;
      std::vector<std::uint8_t> buf(n);
      fill_ordinary(buf.data(), n, c.is_event, 1);
      for (std::size_t from = 0; from <= n; ++from) {
        EXPECT_EQ(fn(buf, from), n) << impl.name << " " << c.name << " from=" << from;
      }
      for (const std::size_t e : event_positions) {
        auto with_event = buf;
        with_event[e] = c.name[0] == 'i' ? '-' : (c.name[0] == 's' ? '"' : '\n');
        for (std::size_t from = 0; from <= n; ++from) {
          EXPECT_EQ(fn(with_event, from), ref(with_event, from))
              << impl.name << " " << c.name << " event=" << e << " from=" << from;
        }
      }
      // 每个字节值放在第一块和第二块各一次，覆盖事件集合在全部 256 个值上的定义。
      for (unsigned x = 0; x < 256; ++x) {
        for (const std::size_t e : {std::size_t{5}, std::size_t{70}}) {
          auto one = buf;
          one[e] = static_cast<std::uint8_t>(x);
          const std::size_t expected = c.is_event(static_cast<std::uint8_t>(x)) ? e : n;
          EXPECT_EQ(ref(one, 0), expected) << c.name << " x=" << x;
          EXPECT_EQ(fn(one, 0), expected) << impl.name << " " << c.name << " x=" << x;
        }
      }
    }
  }
}

#if defined(__unix__) || defined(__APPLE__)
TEST(Ch11, SkipGuardPage) {
  test::GuardedBuffer guard;
  std::vector<std::size_t> lengths;
  for (std::size_t n = 0; n <= 129; ++n) {
    lengths.push_back(n);
  }
  for (const std::size_t n : {255u, 256u, 257u, 1000u}) {
    lengths.push_back(n);
  }
  for (const auto &impl : skippers_impls()) {
    for (const SkipCase &c : skip_cases) {
      SkipFn *fn = impl.skip.*c.member;
      for (const std::size_t n : lengths) {
        std::uint8_t *p = guard.tail(n);
        fill_ordinary(p, n, c.is_event, static_cast<std::uint32_t>(n));
        const Bytes in(p, n);
        // from == n 时一个字节也不能读，n = 0 时 p 指向不可访问页。
        for (const std::size_t from : {std::size_t{0}, n / 2, n - std::min<std::size_t>(n, 1), n}) {
          EXPECT_EQ(fn(in, from), n) << impl.name << " " << c.name << " n=" << n;
        }
      }
    }
  }
}
#endif

TEST(Ch11, FastMatchesScalarOnSpecialInputs) {
  for (const std::string &text : special_inputs()) {
    const auto in = to_bytes(text);
    const Outcome expected = run([&] { return tokenize_scalar(in); });
    EXPECT_FALSE(expected.error) << expected << " input=" << text;
    for (const auto &impl : skippers_impls()) {
      EXPECT_EQ(run([&] { return tokenize_fast(in, impl.skip); }), expected)
          << impl.name << " input=" << text;
    }
  }
  // 两个手算的长度：300 个 'a' 是一个 identifier，字符串 "\\\"\\\"" 共 10 字节。
  EXPECT_EQ(tokenize_scalar(to_bytes(std::string(300, 'a'))),
            (std::vector<Token>{{Kind::identifier, 0, 300}}));
  EXPECT_EQ(tokenize_scalar(to_bytes("\"\\\\\\\"\\\\\\\"\"")),
            (std::vector<Token>{{Kind::string, 0, 10}}));
}

TEST(Ch11, RandomPrograms) {
  for (std::uint32_t seed = 0; seed < 300; ++seed) {
    // 前 200 个是短 token 程序，后 100 个含长 token，长度跨越多个块。
    const Program p = random_program(seed, 60, seed < 200 ? 6 : 300);
    ASSERT_EQ(tokenize_scalar(p.bytes), p.tokens) << "seed=" << seed;
    for (const auto &impl : skippers_impls()) {
      EXPECT_EQ(tokenize_fast(p.bytes, impl.skip), p.tokens) << impl.name << " seed=" << seed;
    }
  }
}

TEST(Ch11, MutatedPrograms) {
  std::size_t errors = 0;
  for (std::uint32_t seed = 0; seed < 600; ++seed) {
    const auto in = mutate(random_program(seed, 40, seed % 2 ? 8 : 150).bytes, seed);
    const Outcome expected = run([&] { return tokenize_scalar(in); });
    errors += expected.error;
    for (const auto &impl : skippers_impls()) {
      EXPECT_EQ(run([&] { return tokenize_fast(in, impl.skip); }), expected)
          << impl.name << " seed=" << seed;
    }
  }
  // 改坏的程序中应有相当一部分出错，否则这个测试没有检查错误路径。
  EXPECT_GT(errors, 150u);
}

TEST(Ch11, StringEndOne) {
  for (std::uint32_t seed = 0; seed < 40; ++seed) {
    std::mt19937 rng(seed);
    std::vector<std::uint8_t> s(150);
    for (auto &x : s) {
      const auto r = rng() % 10;
      x = r < 2 ? '\\' : (r < 3 ? '"' : 'a');
    }
    for (const auto &impl : skippers_impls()) {
      for (std::size_t from = 0; from <= s.size(); ++from) {
        EXPECT_EQ(string_end_one(s, from, impl.skip.string), string_end_scalar(s, from))
            << impl.name << " seed=" << seed << " from=" << from;
      }
    }
  }
}

// ---- 练习 ----
namespace {
Outcome run_chunked(const std::vector<std::uint8_t> &in, std::mt19937 &rng) {
  return run([&] {
    Lexer lexer;
    std::size_t i = 0;
    while (i < in.size()) {
      const std::size_t len = std::min<std::size_t>(1 + rng() % 97, in.size() - i);
      lexer.feed(Bytes(in).subspan(i, len));
      i += len;
    }
    return lexer.finish();
  });
}
} // namespace

TEST(Ch11Exercise, StreamingLexer) {
  test::exercise([] {
    std::mt19937 rng(0xc11);
    std::vector<std::vector<std::uint8_t>> inputs;
    for (const std::string &text : special_inputs()) {
      inputs.push_back(to_bytes(text));
    }
    for (const char *text : {"\"abc", "a /", "a/", "x // c", "12", "12ab", "\"\\"}) {
      inputs.push_back(to_bytes(text));
    }
    for (std::uint32_t seed = 0; seed < 100; ++seed) {
      inputs.push_back(random_program(seed, 40, seed % 2 ? 6 : 200).bytes);
      inputs.push_back(mutate(random_program(seed, 40, 20).bytes, seed));
    }
    for (const auto &in : inputs) {
      const Outcome expected = run([&] { return tokenize_scalar(in); });
      for (int round = 0; round < 3; ++round) {
        EXPECT_EQ(run_chunked(in, rng), expected) << std::string(in.begin(), in.end());
      }
    }
    // 两段切分的每个切点：待定 /、块末反斜杠、跨块的 identifier 与整数后的字母都会落在切点上。
    for (const char *text : {"ab12 \"q\\\\\"z\\\"\" //c\n(3)", "a//b\n12ab", "x \"\\\"", "a/"}) {
      const auto in = to_bytes(text);
      const Outcome expected = run([&] { return tokenize_scalar(in); });
      for (std::size_t k = 0; k <= in.size(); ++k) {
        const Outcome got = run([&] {
          Lexer lexer;
          lexer.feed(Bytes(in).first(k));
          lexer.feed(Bytes(in).subspan(k));
          return lexer.finish();
        });
        EXPECT_EQ(got, expected) << text << " k=" << k;
      }
    }
  });
}

TEST(Ch11Exercise, MultiEvent) {
  test::exercise([] {
    for (const auto &impl : string_end_multi_impls()) {
      for (std::uint32_t seed = 0; seed < 40; ++seed) {
        std::mt19937 rng(seed);
        // 反斜杠占比随 seed 变化，长串反斜杠会跨过块边界。
        std::vector<std::uint8_t> s(300);
        for (auto &x : s) {
          const auto r = rng() % 40;
          x = r < seed ? '\\' : (r == 39 ? '"' : 'a');
        }
        for (std::size_t from = 0; from <= s.size(); ++from) {
          EXPECT_EQ(impl.fn(s, from), string_end_scalar(s, from))
              << impl.name << " seed=" << seed << " from=" << from;
        }
      }
#if defined(__unix__) || defined(__APPLE__)
      test::GuardedBuffer guard;
      for (std::size_t n = 0; n <= 200; ++n) {
        std::uint8_t *p = guard.tail(n);
        for (std::size_t i = 0; i < n; ++i) {
          p[i] = (i % 2) ? '\\' : 'a';
        }
        EXPECT_EQ(impl.fn(Bytes(p, n), 0), string_end_scalar(Bytes(p, n), 0))
            << impl.name << " n=" << n;
      }
#endif
    }
  });
}
