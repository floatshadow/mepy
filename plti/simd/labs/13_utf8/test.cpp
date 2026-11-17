#include "kernels.hpp"
#include "simd/testing.hpp"
#include <cstring>
#include <random>
#include <string>

using namespace simd;
using namespace simd::ch13;

namespace {
using Buf = std::vector<std::uint8_t>;

void append_utf8(Buf &out, std::uint32_t cp) {
  if (cp < 0x80) {
    out.push_back(static_cast<std::uint8_t>(cp));
  } else if (cp < 0x800) {
    out.push_back(static_cast<std::uint8_t>(0xC0 | (cp >> 6)));
    out.push_back(static_cast<std::uint8_t>(0x80 | (cp & 0x3F)));
  } else if (cp < 0x10000) {
    out.push_back(static_cast<std::uint8_t>(0xE0 | (cp >> 12)));
    out.push_back(static_cast<std::uint8_t>(0x80 | ((cp >> 6) & 0x3F)));
    out.push_back(static_cast<std::uint8_t>(0x80 | (cp & 0x3F)));
  } else {
    out.push_back(static_cast<std::uint8_t>(0xF0 | (cp >> 18)));
    out.push_back(static_cast<std::uint8_t>(0x80 | ((cp >> 12) & 0x3F)));
    out.push_back(static_cast<std::uint8_t>(0x80 | ((cp >> 6) & 0x3F)));
    out.push_back(static_cast<std::uint8_t>(0x80 | (cp & 0x3F)));
  }
}

// 四种长度的字符各占四分之一，码点在各自区间内均匀分布，并跳过代理项。
Buf random_text(std::size_t chars, std::uint32_t seed) {
  std::mt19937 rng(seed);
  const std::uint32_t lo[] = {0, 0x80, 0x800, 0x10000};
  const std::uint32_t hi[] = {0x7F, 0x7FF, 0xFFFF, 0x10FFFF};
  Buf out;
  for (std::size_t c = 0; c < chars; ++c) {
    const unsigned k = rng() % 4;
    std::uint32_t cp = lo[k] + rng() % (hi[k] - lo[k] + 1);
    if (cp >= 0xD800 && cp <= 0xDFFF) {
      cp -= 0x800;
    }
    append_utf8(out, cp);
  }
  return out;
}

Buf ascii(std::size_t n) { return Buf(n, 'a'); }

Buf concat(const Buf &a, const Buf &b) {
  Buf r = a;
  r.insert(r.end(), b.begin(), b.end());
  return r;
}

// 每个实现都与给定的期望值比较，失败信息带上输入的十六进制。
void expect_all(const Buf &in, bool expected, const std::string &what) {
  for (const auto &impl : validate_impls()) {
    EXPECT_EQ(impl.fn(in), expected) << impl.name << " " << what << " n=" << in.size();
  }
}

std::string hex(const Buf &b) {
  std::string s;
  char tmp[4];
  for (const auto x : b) {
    std::snprintf(tmp, sizeof tmp, "%02X ", x);
    s += tmp;
  }
  return s;
}
} // namespace

TEST(Ch13, EmptyIsValid) { expect_all({}, true, "empty"); }

// 13.1 节规则表每一行的第二字节边界，以及非法首字节。
struct Case {
  Buf bytes;
  bool valid;
};
const Case boundary_cases[] = {
    {{0x7F}, true},
    {{0x80}, false}, // 孤立的 continuation
    {{0xBF}, false},
    {{0xC0, 0x80}, false}, // U+0000 的过长编码
    {{0xC1, 0xBF}, false}, // U+007F 的过长编码
    {{0xC2, 0x80}, true},  // U+0080
    {{0xDF, 0xBF}, true},  // U+07FF
    {{0xC2, 0x7F}, false},
    {{0xC2, 0xC0}, false},
    {{0xE0, 0x9F, 0xBF}, false}, // U+07FF 的过长编码
    {{0xE0, 0xA0, 0x80}, true},  // U+0800
    {{0xE0, 0x80, 0x80}, false}, // U+0000 的过长编码
    {{0xE1, 0x80, 0x80}, true},
    {{0xEC, 0xBF, 0xBF}, true},
    {{0xED, 0x9F, 0xBF}, true},  // U+D7FF
    {{0xED, 0xA0, 0x80}, false}, // U+D800
    {{0xED, 0xBF, 0xBF}, false}, // U+DFFF
    {{0xEE, 0x80, 0x80}, true},  // U+E000
    {{0xEF, 0xBF, 0xBF}, true},  // U+FFFF
    {{0xE1, 0x80, 0x7F}, false}, // 第三字节不是 continuation
    {{0xE1, 0x80, 0xC0}, false},
    {{0xF0, 0x8F, 0xBF, 0xBF}, false}, // U+FFFF 的过长编码
    {{0xF0, 0x80, 0x80, 0x80}, false},
    {{0xF0, 0x90, 0x80, 0x80}, true}, // U+10000
    {{0xF1, 0x80, 0x80, 0x80}, true},
    {{0xF3, 0xBF, 0xBF, 0xBF}, true},
    {{0xF4, 0x8F, 0xBF, 0xBF}, true},  // U+10FFFF
    {{0xF4, 0x90, 0x80, 0x80}, false}, // U+110000
    {{0xF4, 0x8F, 0xBF, 0x7F}, false}, // 第四字节不是 continuation
    {{0xF5, 0x80, 0x80, 0x80}, false},
    {{0xF7, 0xBF, 0xBF, 0xBF}, false},
    {{0xF8, 0x88, 0x80, 0x80, 0x80}, false},
    {{0xFF}, false},
    {{0xE4, 0xB8, 0xAD, 0x80}, false}, // 多一个 continuation
    {{0x41, 0xE4, 0xB8, 0xAD, 0xF0, 0x9F, 0x98, 0x80}, true}, // 13.3 节的 "A中😀"
    {{0xE4, 0xB8, 0x41, 0x80}, false}, // 13.3 节：位置 2 缺、位置 3 多一个 continuation
    {{0xE4, 0xB8, 0x41}, false},       // 13.5 节：缺少第三字节
    {{0xC2, 0x80, 0x80}, false},       // 13.5 节：多余的 continuation
    {{0xE4, 0xB8}, false},             // EOF 截断
    {{0xF0, 0x9F, 0x98}, false},
    {{0xC2}, false},
};

TEST(Ch13, BoundaryCases) {
  for (const auto &c : boundary_cases) {
    EXPECT_EQ(validate_scalar(c.bytes), c.valid) << hex(c.bytes);
    // 放在块边界前后：前面补 ASCII 使序列跨越 16 与 64 字节边界，后面可选地接一个整块 ASCII。
    for (const std::size_t offset : {0, 13, 14, 15, 16, 61, 62, 63, 64}) {
      const Buf in = concat(ascii(offset), c.bytes);
      expect_all(in, c.valid, hex(c.bytes) + "offset=" + std::to_string(offset));
      expect_all(concat(in, ascii(64)), c.valid, hex(c.bytes) + "+ascii");
    }
  }
}

// 全部 Unicode 标量值，逐个单独验证，再按码点顺序拼成每段约 16 KB 的缓冲区。
TEST(Ch13, AllScalarValues) {
  const auto impls = validate_impls();
  Buf chunk, one;
  for (std::uint32_t cp = 0; cp <= 0x10FFFF; ++cp) {
    if (cp >= 0xD800 && cp <= 0xDFFF) {
      continue;
    }
    one.clear();
    append_utf8(one, cp);
    append_utf8(chunk, cp);
    for (const auto &impl : impls) {
      if (!impl.fn(one)) {
        ADD_FAILURE() << impl.name << " 拒绝了 U+" << std::hex << cp;
        return;
      }
    }
    if (chunk.size() >= 4096 * 4 || cp == 0x10FFFF) {
      for (const auto &impl : impls) {
        ASSERT_TRUE(impl.fn(chunk)) << impl.name << " cp<=" << std::hex << cp;
      }
      chunk.clear();
    }
  }
}

// 正文 13.4 节的手算例子。
TEST(Ch13, LookupExamples) {
  EXPECT_EQ(special_cases(0xED, 0xA0), SURROGATE);
  EXPECT_EQ(special_cases(0xE0, 0x80), OVERLONG_3);
  EXPECT_EQ(special_cases(0xE0, 0xA0), 0);
  EXPECT_EQ(special_cases(0xF0, 0x8F), OVERLONG_4);
  EXPECT_EQ(special_cases(0xF4, 0x90), TOO_LARGE);
  EXPECT_EQ(special_cases(0xF5, 0x80), TOO_LARGE_1000);
  EXPECT_EQ(special_cases(0xC1, 0xBF), OVERLONG_2);
  EXPECT_EQ(special_cases(0x41, 0x80), TOO_LONG);
  EXPECT_EQ(special_cases(0xE4, 0x41), TOO_SHORT);
  EXPECT_EQ(special_cases(0xB8, 0xAD), TWO_CONTS);
  EXPECT_EQ(special_cases(0xE4, 0xB8), 0);
  EXPECT_EQ(special_cases(0xB8, 0x41), 0);
  EXPECT_EQ(special_cases(0xC2, 0x80), 0);
}

// 13.5 节逐位置的表：special_cases 与 must23 的标量模型，输入之前按 0 处理。
TEST(Ch13, ErrorVectorExample) {
  const auto subs = [](unsigned a, unsigned b) { return a > b ? a - b : 0u; };
  const auto errors = [&](const Buf &in) {
    Buf e(in.size());
    for (std::size_t i = 0; i < in.size(); ++i) {
      const unsigned p1 = i >= 1 ? in[i - 1] : 0, p2 = i >= 2 ? in[i - 2] : 0;
      const unsigned p3 = i >= 3 ? in[i - 3] : 0;
      const unsigned must23 = (subs(p2, 0xE0 - 0x80) | subs(p3, 0xF0 - 0x80)) & 0x80;
      e[i] = static_cast<std::uint8_t>(
          special_cases(static_cast<std::uint8_t>(p1), in[i]) ^ must23);
    }
    return e;
  };
  EXPECT_EQ(errors({0xE4, 0xB8, 0x41, 0x80}), (Buf{0x00, 0x00, 0x80, TOO_LONG}));
  EXPECT_EQ(errors({0x41, 0xE4, 0xB8, 0xAD, 0xF0, 0x9F, 0x98, 0x80}), Buf(8, 0));
  EXPECT_EQ(subs(0xE4, 0x60), 0x84u);
  EXPECT_EQ(subs(0xDF, 0x60), 0x7Fu);
  EXPECT_EQ(subs(0xC2, 0x60), 0x62u);
}

// 三张表的语义：对全部 65536 个相邻字节对，低 7 位非零当且仅当这一对违反 13.1 节的规则，
// bit 7 恰好标记"continuation 之后的 continuation"。
TEST(Ch13, SpecialCasesMatchRules) {
  for (unsigned a = 0; a < 256; ++a) {
    for (unsigned b = 0; b < 256; ++b) {
      const bool b_cont = (b & 0xC0) == 0x80;
      const LeadRule r = lead_rule(static_cast<std::uint8_t>(a));
      bool bad;
      if (a < 0x80) {
        bad = b_cont; // ASCII 之后不能是 continuation
      } else if (a < 0xC0) {
        bad = false; // continuation 之后的约束由第三、第四字节检查负责
      } else {
        bad = !(r.length >= 2 && b >= r.lo && b <= r.hi);
      }
      const std::uint8_t sc = special_cases(static_cast<std::uint8_t>(a),
                                            static_cast<std::uint8_t>(b));
      ASSERT_EQ((sc & 0x7F) != 0, bad) << std::hex << a << " " << b;
      ASSERT_EQ((sc & 0x80) != 0, a >= 0x80 && a < 0xC0 && b_cont) << std::hex << a << " " << b;
    }
  }
}

// 24 个代表字节覆盖每条区间边界。所有长度为 4 的组合放在两个位置：
// 跨越第 64 字节（也是第 4 个 16 字节边界），以及输入末尾。
TEST(Ch13, ByteClassProduct) {
  const std::uint8_t reps[] = {0x00, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF,
                               0xC0, 0xC1, 0xC2, 0xDF, 0xE0, 0xE1, 0xEC, 0xED,
                               0xEE, 0xEF, 0xF0, 0xF1, 0xF3, 0xF4, 0xF5, 0xFF};
  const auto impls = validate_impls();
  Buf mid = ascii(70), end = ascii(66);
  for (const auto a : reps) {
    for (const auto b : reps) {
      for (const auto c : reps) {
        for (const auto d : reps) {
          const std::uint8_t q[4] = {a, b, c, d};
          std::memcpy(mid.data() + 62, q, 4);
          std::memcpy(end.data() + 62, q, 4);
          const bool want_mid = validate_scalar(mid), want_end = validate_scalar(end);
          for (const auto &impl : impls) {
            ASSERT_EQ(impl.fn(mid), want_mid) << impl.name << " mid " << hex(Buf(q, q + 4));
            ASSERT_EQ(impl.fn(end), want_end) << impl.name << " end " << hex(Buf(q, q + 4));
          }
        }
      }
    }
  }
}

// 合法文本上的三种局部破坏：替换一个字节、删掉末尾若干字节、插入一个 continuation。
TEST(Ch13, MutationsMatchScalar) {
  const auto impls = validate_impls();
  std::mt19937 rng(0x13);
  for (const std::uint32_t seed : {1u, 2u, 3u}) {
    const Buf text = random_text(60, seed);
    expect_all(text, true, "text");
    for (std::size_t i = 0; i < text.size(); ++i) {
      for (int t = 0; t < 4; ++t) {
        Buf m = text;
        m[i] = static_cast<std::uint8_t>(rng());
        const bool want = validate_scalar(m);
        for (const auto &impl : impls) {
          ASSERT_EQ(impl.fn(m), want) << impl.name << " replace i=" << i << " " << hex(m);
        }
      }
      Buf ins = text;
      ins.insert(ins.begin() + static_cast<std::ptrdiff_t>(i), std::uint8_t{0x80});
      expect_all(ins, false, "insert i=" + std::to_string(i));
      const Buf cut(text.begin(), text.begin() + static_cast<std::ptrdiff_t>(i));
      expect_all(cut, validate_scalar(cut), "cut i=" + std::to_string(i));
    }
  }
}

// 错误或合法多字节字符落在 16 与 64 字节边界前后。
TEST(Ch13, ErrorsAtBlockBoundaries) {
  const Buf zhong = {0xE4, 0xB8, 0xAD}; // U+4E2D
  const Buf emoji = {0xF0, 0x9F, 0x98, 0x80};
  for (const std::size_t p : {15, 16, 17, 63, 64, 65, 127, 128}) {
    Buf in = ascii(140);
    in[p] = 0x80;
    expect_all(in, false, "stray p=" + std::to_string(p));
    in[p] = 0xE4;
    expect_all(in, false, "lead p=" + std::to_string(p));
    for (std::size_t s = 0; s < 4; ++s) {
      Buf ok = ascii(140);
      std::copy(emoji.begin(), emoji.end(), ok.begin() + static_cast<std::ptrdiff_t>(p - s));
      expect_all(ok, true, "emoji p=" + std::to_string(p - s));
      ok[p] = 0x41; // 破坏其中一个字节
      expect_all(ok, false, "broken emoji p=" + std::to_string(p - s));
    }
    Buf ok3 = ascii(140);
    std::copy(zhong.begin(), zhong.end(), ok3.begin() + static_cast<std::ptrdiff_t>(p - 1));
    expect_all(ok3, true, "zhong p=" + std::to_string(p - 1));
  }
}

// 上一块以未完成序列结束，下一块全 ASCII（13.7 节的 ASCII 快路径）。
TEST(Ch13, IncompleteBeforeAsciiBlock) {
  const Buf heads[] = {{0xC2}, {0xE4}, {0xE4, 0xB8}, {0xF0}, {0xF0, 0x9F}, {0xF0, 0x9F, 0x98}};
  for (const std::size_t block : {16, 64}) {
    for (const auto &h : heads) {
      for (const std::size_t after : {block, 2 * block, block + 5}) {
        const Buf in = concat(concat(ascii(block - h.size()), h), ascii(after));
        expect_all(in, false, "block=" + std::to_string(block) + " " + hex(h));
      }
      // 整块都是 continuation 或首字节结尾，紧接 ASCII 的情形放在输入末尾也要报错。
      expect_all(concat(ascii(block - h.size()), h), false, "eof " + hex(h));
    }
  }
}

// 长度不是块长倍数时，原生实现只用 memcpy 读尾部，不越过第 n 个字节。
TEST(Ch13, GuardPage) {
  test::GuardedBuffer guard;
  const Buf text = random_text(80, 7);
  for (std::size_t n = 0; n <= 130 && n <= text.size(); ++n) {
    std::uint8_t *p = guard.tail(n);
    std::memcpy(p, text.data(), n);
    const Bytes in(p, n);
    for (const auto &impl : validate_impls()) {
      EXPECT_EQ(impl.fn(in), validate_scalar(in)) << impl.name << " n=" << n;
    }
  }
}

// 较长的随机文本，长度跨过多个块，并在末尾一个字节处破坏。
TEST(Ch13, LongText) {
  const Buf text = random_text(5000, 11);
  expect_all(text, true, "long");
  Buf bad = text;
  bad[bad.size() - 1] = 0xFF;
  expect_all(bad, false, "long bad tail");
}

// ---- 练习 ----

namespace {
bool stream_validate(Bytes in, std::mt19937 &rng) {
  Utf8Stream s;
  std::size_t i = 0;
  while (i < in.size()) {
    const std::size_t k = std::min<std::size_t>(1 + rng() % 97, in.size() - i);
    s.feed(in.subspan(i, k));
    i += k;
  }
  return s.finish();
}

// first_error 契约的直接定义：使 in[0..p) 合法的最大 p。
std::size_t longest_valid_prefix(Bytes in) {
  for (std::size_t p = in.size() + 1; p-- > 0;) {
    if (validate_scalar(in.first(p))) {
      return p;
    }
  }
  return 0;
}
} // namespace

TEST(Ch13Exercise, Streaming) {
  test::exercise([] {
    std::mt19937 rng(0x5eed);
    {
      Utf8Stream empty;
      EXPECT_TRUE(empty.finish());
    }
    for (const auto &c : boundary_cases) {
      EXPECT_EQ(stream_validate(c.bytes, rng), c.valid) << hex(c.bytes);
      // 逐字节喂入：每个序列都被切开。
      Utf8Stream s;
      for (const auto x : c.bytes) {
        s.feed(Bytes(&x, 1));
      }
      EXPECT_EQ(s.finish(), c.valid) << "bytewise " << hex(c.bytes);
    }
    for (const std::uint32_t seed : {1u, 2u, 3u, 4u}) {
      const Buf text = random_text(400, seed);
      for (int trial = 0; trial < 20; ++trial) {
        Buf m = text;
        if (trial > 0) {
          m[rng() % m.size()] = static_cast<std::uint8_t>(rng());
        }
        EXPECT_EQ(stream_validate(m, rng), validate_scalar(m)) << "seed=" << seed;
      }
      const Buf cut(text.begin(), text.end() - 1);
      EXPECT_EQ(stream_validate(cut, rng), validate_scalar(cut));
    }
  });
}

TEST(Ch13Exercise, FirstError) {
  test::exercise([] {
    const auto impls = first_error_impls();
    // 手算的例子：首个出错字符的起点。
    const std::pair<Buf, std::size_t> hand[] = {
        {{}, 0},
        {{0x41, 0x42}, 2},
        {{0x41, 0x80}, 1},             // 多余的 continuation
        {{0xE0, 0x80, 0x80}, 0},       // 过长编码，错在首字节开始的字符
        {{0x41, 0xE4, 0xB8}, 1},       // EOF 截断
        {{0xE4, 0xB8, 0xAD, 0xFF}, 3}, // 非法首字节
    };
    for (const auto &[in, want] : hand) {
      for (const auto &impl : impls) {
        EXPECT_EQ(impl.fn(in), want) << impl.name << " " << hex(in);
      }
    }
    std::mt19937 rng(0xe7);
    for (const std::uint32_t seed : {1u, 2u}) {
      const Buf text = random_text(150, seed);
      for (std::size_t i = 0; i < text.size(); i += 3) {
        Buf m = text;
        m[i] = static_cast<std::uint8_t>(rng());
        const std::size_t want = longest_valid_prefix(m);
        for (const auto &impl : impls) {
          ASSERT_EQ(impl.fn(m), want) << impl.name << " i=" << i;
        }
      }
    }
    // 长输入：错误分别落在第一块、块边界与最后一块。
    const Buf text = random_text(3000, 9);
    const std::size_t where[] = {5, 63, 64, text.size() - 2};
    for (const std::size_t i : where) {
      Buf m = text;
      m[i] = 0xFF;
      const std::size_t want = first_error_scalar(m);
      for (const auto &impl : impls) {
        EXPECT_EQ(impl.fn(m), want) << impl.name << " i=" << i;
      }
    }
    for (const auto &impl : impls) {
      EXPECT_EQ(impl.fn(text), text.size()) << impl.name;
    }
  });
}
