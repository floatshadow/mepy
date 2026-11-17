// 第 23 章：三个项目的验收测试。参考实现取自前面各章，不依赖读者的实现细节。
// 每个测试都包在 test::exercise 中，项目函数仍是 todo 时显示 skipped。
#include "compressed_index/project.hpp"
#include "hash_or_matcher/project.hpp"
#include "simd/testing.hpp"
#include "text/project.hpp"
#include <algorithm>
#include <iterator>
#include <optional>
#include <random>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using namespace simd;

// ---- 项目 A ----
namespace {
using ch23::text::CsvError;
using ch23::text::CsvImporter;
using ch23::text::Field;

std::vector<Field> import_chunks(const std::vector<std::string_view> &chunks) {
  CsvImporter importer;
  for (const auto c : chunks) {
    // 每个 chunk 先复制到临时缓冲区再喂入，feed 返回后缓冲区被覆盖。
    std::vector<std::uint8_t> buffer(c.begin(), c.end());
    importer.feed(buffer);
    std::fill(buffer.begin(), buffer.end(), std::uint8_t{'#'});
  }
  return importer.finish();
}

// 按 cuts 中递增的切点把 s 切成若干 chunk（允许空 chunk）。
std::vector<std::string_view> split(std::string_view s, const std::vector<std::size_t> &cuts) {
  std::vector<std::string_view> chunks;
  std::size_t at = 0;
  for (const auto c : cuts) {
    chunks.push_back(s.substr(at, c - at));
    at = c;
  }
  chunks.push_back(s.substr(at));
  return chunks;
}

std::vector<std::size_t> random_cuts(std::size_t n, std::mt19937 &rng) {
  std::vector<std::size_t> cuts;
  for (std::size_t at = 0; at <= n; at += rng() % 8) { // 步长 0 产生空 chunk
    cuts.push_back(at);
  }
  return cuts;
}

// 合法 CSV：未加引号的字段、空字段，以及内容含逗号、LF、CR 与 "" 的引号字段，LF 或 CRLF 行尾。
std::string random_csv(std::mt19937 &rng) {
  static const char *const pieces[] = {"a", "bc", ",", "\n", "\r", "\"\"", "\r\n"};
  std::string s;
  const unsigned rows = rng() % 6;
  for (unsigned r = 0; r < rows; ++r) {
    const unsigned columns = 1 + rng() % 4;
    for (unsigned c = 0; c < columns; ++c) {
      if (c > 0) {
        s += ',';
      }
      switch (rng() % 4) {
      case 0:
        break; // 空字段
      case 1:
        s += "x1";
        break;
      default:
        s += '"';
        for (unsigned k = rng() % 4; k > 0; --k) {
          s += pieces[rng() % 7];
        }
        s += '"';
      }
    }
    if (r + 1 < rows || rng() % 2 == 0) { // 最后一行可以没有行尾
      s += rng() % 2 ? "\n" : "\r\n";
    }
  }
  return s;
}
} // namespace

// 引号字段与 CRLF 都被切在 chunk 之间。a,"b,c""d"␍⏎x 共 13 字节：
// 第二个字段的内容 b,c""d 从位置 3 开始，长 6；CR 在位置 10，LF 在下一个 chunk 的开头。
TEST(Ch23ProjectA, QuotesAndCrlfAcrossChunks) {
  test::exercise([] {
    const std::vector<std::string_view> chunks = {"a,\"b", ",c\"\"d\"\r", "\nx"};
    const std::vector<Field> expected = {{0, 1, 0, 0}, {3, 6, 0, 1}, {12, 1, 1, 0}};
    EXPECT_EQ(import_chunks(chunks), expected);
    EXPECT_EQ(ch12::csv_fields_scalar(bytes("a,\"b,c\"\"d\"\r\nx")), expected);
    // "" 被切成两半：AfterQuote 状态跨过 chunk 边界。
    EXPECT_EQ(import_chunks({"a,\"b,c\"", "\"d\"\r", "\nx"}), expected);
  });
}

TEST(Ch23ProjectA, EmptyStreamEmptyLineEmptyField) {
  test::exercise([] {
    EXPECT_TRUE(import_chunks({}).empty());
    EXPECT_TRUE(import_chunks({"", ""}).empty());
    // a⏎⏎b：中间的空行是一个空字段。
    const std::vector<Field> lines = {{0, 1, 0, 0}, {2, 0, 1, 0}, {3, 1, 2, 0}};
    EXPECT_EQ(import_chunks({"a\n", "\nb"}), lines);
    // 逗号之后到达 EOF：最后还有一个空字段，它的 offset 是流的总长度。
    const std::vector<Field> trailing = {{0, 1, 0, 0}, {2, 0, 0, 1}};
    EXPECT_EQ(import_chunks({"a", ","}), trailing);
    // 空的引号字段。
    const std::vector<Field> quoted = {{1, 0, 0, 0}};
    EXPECT_EQ(import_chunks({"\"", "\"\n"}), quoted);
  });
}

// 每个违规位置都在第二个 chunk 中，绝对位置与 chunk 内的相对位置不同。
TEST(Ch23ProjectA, ErrorsUseAbsoluteOffsets) {
  test::exercise([] {
    struct Bad {
      std::vector<std::string_view> chunks;
      std::size_t offset;
    };
    const Bad bad[] = {
        {{"abc,", "d\"e"}, 5},    // 未加引号的字段中出现引号
        {{"x,\"ab", "\"y"}, 6},   // 闭引号之后不是分隔符
        {{"a\r", "b"}, 2},        // CR 之后不是 LF
        {{"a,\"b", "c"}, 5},      // 引号没有闭合：offset 是流的总长度
        {{"ab", "\r"}, 3},        // 以 CR 结束
    };
    for (const auto &b : bad) {
      std::string whole;
      for (const auto c : b.chunks) {
        whole += c;
      }
      try {
        ch12::csv_fields_scalar(bytes(whole));
        ADD_FAILURE() << "参考实现没有报错：" << whole;
      } catch (const CsvError &e) {
        EXPECT_EQ(e.offset, b.offset) << "参考实现：" << whole;
      }
      try {
        import_chunks(b.chunks);
        ADD_FAILURE() << "没有报错：" << whole;
      } catch (const CsvError &e) {
        EXPECT_EQ(e.offset, b.offset) << whole;
      }
    }
  });
}

TEST(Ch23ProjectA, FeedAfterFinish) {
  test::exercise([] {
    CsvImporter importer;
    importer.feed(bytes("a"));
    EXPECT_EQ(importer.finish().size(), 1u);
    // Todo 也派生自 std::logic_error，所以先在上面确认 feed 与 finish 已实现。
    EXPECT_THROW(importer.feed(bytes("b")), std::logic_error);
    EXPECT_THROW(importer.finish(), std::logic_error);
  });
}

TEST(Ch23ProjectA, RandomChunkingMatchesReference) {
  test::exercise([] {
    std::mt19937 rng(23);
    for (int t = 0; t < 300; ++t) {
      const std::string s = random_csv(rng);
      const auto expected = ch12::csv_fields_scalar(bytes(s));
      EXPECT_EQ(import_chunks(split(s, random_cuts(s.size(), rng))), expected) << s;
      std::vector<std::size_t> every_byte(s.size());
      for (std::size_t i = 0; i < s.size(); ++i) {
        every_byte[i] = i;
      }
      EXPECT_EQ(import_chunks(split(s, every_byte)), expected) << s;
    }
  });
}

TEST(Ch23ProjectA, UnescapeAndColumnU64) {
  test::exercise([] {
    using ch23::text::U64Cell;
    EXPECT_EQ(ch23::text::unescape(bytes("a\"\"b\"\"")), "a\"b\"");
    EXPECT_EQ(ch23::text::unescape(bytes("")), "");
    EXPECT_THROW(ch23::text::unescape(bytes("a\"b")), std::invalid_argument);

    // 第 1 列依次是：表头 n、42、引号字段 "7"、x、2^64、缺失。
    const std::string_view s = "id,n\n1,42\n2,\"7\"\n3,x\n4,18446744073709551616\n5";
    const auto fields = ch12::csv_fields_scalar(bytes(s));
    const std::vector<U64Cell> expected = {
        {0, std::nullopt}, {1, 42}, {2, 7}, {3, std::nullopt}, {4, std::nullopt}};
    EXPECT_EQ(ch23::text::column_u64(bytes(s), 0, fields, 1), expected);
    // 窗口只含第 2、3 行（从位置 10 开始），只传入这两行的字段。
    const std::span<const Field> rows23(fields.data() + 4, 4);
    const std::vector<U64Cell> part = {{2, 7}, {3, std::nullopt}};
    EXPECT_EQ(ch23::text::column_u64(bytes(s.substr(10, 10)), 10, rows23, 1), part);
    EXPECT_THROW(ch23::text::column_u64(bytes(s.substr(10, 10)), 10, fields, 1),
                 std::out_of_range);
  });
}

// ---- 项目 B ----
namespace {
using ch23::index::EncodedSet;

std::vector<std::uint32_t> reference_intersect(const std::vector<std::uint32_t> &a,
                                               const std::vector<std::uint32_t> &b) {
  std::vector<std::uint32_t> out;
  std::set_intersection(a.begin(), a.end(), b.begin(), b.end(), std::back_inserter(out));
  return out;
}

// 编码后检查三件事：deltas 与第 18 章格式一致、往返、两种参数顺序下的交集。
void check_pair(const std::vector<std::uint32_t> &a, const std::vector<std::uint32_t> &b) {
  const EncodedSet ea = ch23::index::encode(a), eb = ch23::index::encode(b);
  for (const auto *pair : {&a, &b}) {
    const auto &v = *pair;
    std::vector<std::uint32_t> d(v.size());
    for (std::size_t i = 0; i < v.size(); ++i) {
      d[i] = i == 0 ? v[0] : v[i] - v[i - 1];
    }
    const EncodedSet e = ch23::index::encode(v);
    const auto ref = ch18::encode(d);
    EXPECT_EQ(e.deltas.count, ref.count);
    EXPECT_EQ(e.deltas.controls, ref.controls);
    EXPECT_EQ(e.deltas.data, ref.data);
    EXPECT_EQ(ch23::index::decode(e), v);
    EXPECT_GE(ch23::index::encoded_bytes(e), ref.controls.size() + ref.data.size());
  }
  const auto expected = reference_intersect(a, b);
  EXPECT_EQ(ch23::index::intersect(ea, eb), expected) << a.size() << " vs " << b.size();
  EXPECT_EQ(ch23::index::intersect(eb, ea), expected) << b.size() << " vs " << a.size();
}

// 从 start 开始，每步加 1..max_step 中的随机值，共 n 个；超过 2^32 - 1 时提前停止。
std::vector<std::uint32_t> random_set(std::size_t n, std::uint32_t max_step, std::mt19937 &rng,
                                      std::uint64_t start = 0) {
  std::vector<std::uint32_t> v;
  for (std::uint64_t x = start; v.size() < n && x <= UINT32_MAX; x += 1 + rng() % max_step) {
    v.push_back(static_cast<std::uint32_t>(x));
  }
  return v;
}
} // namespace

// {1, 4, 1000} 的差值是 1、3、996。长度 1、1、2 字节，控制字节 = 0 + 0*4 + 1*16 = 16，
// 数据 01 03 E4 03（996 = 0x03E4，小端）。
TEST(Ch23ProjectB, DeltaFormatHandExample) {
  test::exercise([] {
    const std::vector<std::uint32_t> v = {1, 4, 1000};
    const EncodedSet e = ch23::index::encode(v);
    EXPECT_EQ(e.deltas.count, 3u);
    EXPECT_EQ(e.deltas.controls, (std::vector<std::uint8_t>{16}));
    EXPECT_EQ(e.deltas.data, (std::vector<std::uint8_t>{0x01, 0x03, 0xE4, 0x03}));
    check_pair(v, {4, 5, 1000});
    // 23.3 节块摘要的例子：B = 4 时两组的控制字节是 16 与 36，第 1 块的数据从位置 5 开始。
    const std::vector<std::uint32_t> w = {1, 4, 1000, 1003, 1004, 1300, 70000, 70001};
    const EncodedSet ew = ch23::index::encode(w);
    EXPECT_EQ(ew.deltas.controls, (std::vector<std::uint8_t>{16, 36}));
    EXPECT_EQ(ew.deltas.data, (std::vector<std::uint8_t>{0x01, 0x03, 0xE4, 0x03, 0x03, 0x01, 0x28,
                                                         0x01, 0x5C, 0x0C, 0x01, 0x01}));
    check_pair(w, {4, 1003, 1300, 70002});
  });
}

TEST(Ch23ProjectB, EmptyAndSingle) {
  test::exercise([] {
    const std::vector<std::uint32_t> empty, zero = {0}, top = {UINT32_MAX};
    check_pair(empty, empty);
    check_pair(empty, {1, 2, 3});
    check_pair(zero, zero);
    check_pair(top, top);
    check_pair(zero, top);
  });
}

// 大差值：2^32 - 1 本身作为差值（4 字节）以及集合的最大元素。
TEST(Ch23ProjectB, LargeDeltas) {
  test::exercise([] {
    check_pair({0, UINT32_MAX}, {UINT32_MAX});
    check_pair({0, 1, UINT32_MAX - 1, UINT32_MAX}, {1, UINT32_MAX - 1});
    std::mt19937 rng(18);
    // 混合差值：小步长的集合与步长可达 2^24 的集合，跨越 1..4 字节的全部长度。
    check_pair(random_set(5000, 3, rng), random_set(5000, 1u << 24, rng));
  });
}

// 长度比 1:1000，小集合一半元素取自大集合；另有低、高交集率与值域不相交的情况。
TEST(Ch23ProjectB, RatiosAndIntersectionRates) {
  test::exercise([] {
    std::mt19937 rng(20);
    const auto large = random_set(64000, 127, rng);
    std::vector<std::uint32_t> small;
    for (std::size_t i = 0; i < 64; ++i) {
      small.push_back(i % 2 == 0 ? large[i * 1000] : large[i * 1000] + 1);
    }
    small.erase(std::unique(small.begin(), small.end()), small.end());
    check_pair(small, large);

    std::vector<std::uint32_t> evens, odds, high;
    for (std::uint32_t x = 0; x < 20000; ++x) {
      (x % 2 == 0 ? evens : odds).push_back(x);
      if (x % 10 != 0) {
        high.push_back(x);
      }
    }
    check_pair(evens, odds); // 值域交错，交集为空
    check_pair(evens, high); // 交集率高
    check_pair(random_set(3000, 4, rng), random_set(3000, 4, rng, 1u << 20)); // 值域不相交
  });
}

TEST(Ch23ProjectB, InvalidInput) {
  test::exercise([] {
    EXPECT_EQ(ch23::index::decode(ch23::index::encode(std::vector<std::uint32_t>{7})).size(),
              1u);
    EXPECT_THROW(ch23::index::encode(std::vector<std::uint32_t>{3, 3}), std::invalid_argument);
    EXPECT_THROW(ch23::index::encode(std::vector<std::uint32_t>{5, 4}), std::invalid_argument);
    // 截断的数据。
    EncodedSet truncated = ch23::index::encode(std::vector<std::uint32_t>{1, 300, 70000});
    truncated.deltas.data.pop_back();
    EXPECT_THROW(ch23::index::decode(truncated), std::invalid_argument);
    // 差值为 0，以及前缀和回绕：格式合法，但恢复出的值不严格递增。
    const std::uint32_t zero_delta[] = {5, 0};
    EXPECT_THROW(ch23::index::decode({ch18::encode(zero_delta), {}}), std::invalid_argument);
    const std::uint32_t wrap[] = {UINT32_MAX, 1};
    EXPECT_THROW(ch23::index::decode({ch18::encode(wrap), {}}), std::invalid_argument);
  });
}

// ---- 项目 C ----
namespace {
using ch23::matcher::Match;
using ch23::matcher::StreamScanner;

// 参考：逐个模式调用第 16 章的朴素搜索，合并后排序。
std::vector<Match> reference_scan(Bytes text, std::span<const std::string_view> patterns) {
  std::vector<Match> out;
  for (std::size_t k = 0; k < patterns.size(); ++k) {
    for (const auto i : ch16::find_all_scalar(text, bytes(patterns[k]))) {
      out.push_back({i, k});
    }
  }
  std::sort(out.begin(), out.end());
  return out;
}

// 按 sizes 循环取 chunk 长度喂入，拼接各次输出。
std::vector<Match> stream_scan(Bytes text, std::span<const std::string_view> patterns,
                               const std::vector<std::size_t> &sizes) {
  StreamScanner scanner(patterns);
  std::vector<Match> out;
  std::size_t at = 0;
  for (std::size_t k = 0; at < text.size(); ++k) {
    const std::size_t n = std::min(sizes[k % sizes.size()], text.size() - at);
    std::vector<std::uint8_t> buffer(text.begin() + at, text.begin() + at + n);
    const auto part = scanner.feed(buffer);
    std::fill(buffer.begin(), buffer.end(), std::uint8_t{0});
    out.insert(out.end(), part.begin(), part.end());
    at += n;
  }
  const auto rest = scanner.finish();
  out.insert(out.end(), rest.begin(), rest.end());
  return out;
}
} // namespace

TEST(Ch23ProjectC, OverlappingMatches) {
  test::exercise([] {
    const std::string_view patterns[] = {"a", "aa", "aaa"};
    const std::vector<Match> expected = {{0, 0}, {0, 1}, {0, 2}, {1, 0}, {1, 1},
                                         {1, 2}, {2, 0}, {2, 1}, {3, 0}};
    EXPECT_EQ(ch23::matcher::scan(bytes("aaaa"), patterns), expected);
    EXPECT_EQ(reference_scan(bytes("aaaa"), patterns), expected);
    EXPECT_TRUE(ch23::matcher::scan(bytes(""), patterns).empty());
    // 同一个串出现两次，两个下标都输出。
    const std::string_view twice[] = {"ab", "ab"};
    const std::vector<Match> both = {{1, 0}, {1, 1}};
    EXPECT_EQ(ch23::matcher::scan(bytes("xab"), twice), both);
  });
}

// M = 3。feed 只返回 offset + 3 <= T 的匹配，位置 5 的匹配要等第三个 chunk 到达。
TEST(Ch23ProjectC, MatchAcrossChunks) {
  test::exercise([] {
    const std::string_view patterns[] = {"abc"};
    StreamScanner scanner(patterns);
    EXPECT_TRUE(scanner.feed(bytes("xxab")).empty()); // T = 4，起点 <= 1
    EXPECT_EQ(scanner.feed(bytes("cab")), (std::vector<Match>{{2, 0}})); // T = 7，起点 <= 4
    EXPECT_EQ(scanner.feed(bytes("c")), (std::vector<Match>{{5, 0}}));   // T = 8，起点 <= 5
    EXPECT_TRUE(scanner.finish().empty());
    EXPECT_THROW(scanner.feed(bytes("abc")), std::logic_error);
    EXPECT_THROW(scanner.finish(), std::logic_error);
  });
}

// 四个模式，长度 1、3、4、16，嵌入类英文文本，其中一些位置跨过 chunk 边界。
TEST(Ch23ProjectC, FourPatternsStreaming) {
  test::exercise([] {
    const std::string_view long16 = "0123456789abcdef";
    const std::string_view patterns[] = {"e", "the", long16, "the "};
    auto text = ch16::english_like_text(4000);
    for (const std::size_t at : {0, 100, 1020, 2047, 3984}) {
      std::copy(long16.begin(), long16.end(), text.begin() + static_cast<std::ptrdiff_t>(at));
    }
    const auto expected = reference_scan(text, patterns);
    ASSERT_GT(expected.size(), 500u);
    EXPECT_EQ(ch23::matcher::scan(text, patterns), expected);
    const std::vector<std::vector<std::size_t>> plans = {
        {1}, {7}, {15}, {16}, {17}, {64}, {4000}, {0, 3, 1, 40, 2, 16}};
    for (const auto &sizes : plans) {
      EXPECT_EQ(stream_scan(text, patterns, sizes), expected) << "首个 chunk 长度 " << sizes[0];
    }
    // 输入比最长的模式还短。
    const auto shortest = bytes("the");
    EXPECT_EQ(stream_scan(shortest, patterns, {1}), reference_scan(shortest, patterns));
  });
}

TEST(Ch23ProjectC, InvalidPatterns) {
  test::exercise([] {
    const std::string_view ok[] = {"a"};
    EXPECT_TRUE(ch23::matcher::scan(bytes("b"), ok).empty());
    [[maybe_unused]] StreamScanner valid(ok);
    const std::string_view empty_pattern[] = {"a", ""};
    const std::string_view too_long[] = {"0123456789abcdefg"};
    const std::string_view five[] = {"a", "b", "c", "d", "e"};
    const std::vector<std::span<const std::string_view>> bad = {
        {}, empty_pattern, too_long, five};
    for (const auto patterns : bad) {
      EXPECT_THROW(ch23::matcher::scan(bytes("abc"), patterns), std::invalid_argument);
      EXPECT_THROW(StreamScanner{patterns}, std::invalid_argument);
    }
  });
}
