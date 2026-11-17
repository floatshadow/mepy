# 第 19 章 · 哈希元数据与 selection

查找一个字符串 key 时，昂贵的步骤是完整比较：先经过指针找到 key 的存储位置，再逐字节比较。本章把这一步推迟到最后。哈希表为每个槽保存一个 7 位的 fingerprint，连续放在控制数组中，SIMD 一条比较指令检查一组 16 个槽，只有 fingerprint 相同的少数候选才做完整比较。我们先实现组内候选的四个版本（标量、SSE2、AVX-512VL、NEON），再在它们之上搭一个可插入、可删除的简化哈希表，并写出保证查找正确的不变量。最后一节转向数据库过滤：同一组"哪些行满足条件"的信息可以表示为位图（bitmap）、行号列表或压缩后的值，三者适合不同的下游算子。

先修：第 2 章（mask 与位置提取）、第 5 章（compress）、第 7 章（布局与 selection）。

## 本章代码

| 文件 | 内容 |
|---|---|
| `kernels.hpp` | 控制字节约定、候选函数的契约、`Table` 的声明、selection 的契约与 `*_impls()` 列表 |
| `scalar.cpp` | 候选函数与 `select_lt` 的标量参考，教学用哈希 `hash_key` |
| `table.cpp` | 简化哈希表的查找、插入、删除、重建与不变量检查 |
| `x86.cpp` | SSE2 与 AVX-512VL 的候选函数，AVX-512 的 `select_lt` |
| `neon.cpp` | NEON 的候选函数 |
| `exercises.cpp` | 练习占位，完成后删掉 `todo(...)` |
| `test.cpp` | 候选函数的差分测试、哈希表的边界场景与随机操作对照、selection 的三种表示 |

```sh
cmake --build --preset release && ./build/release/labs/19_hash_selection/ch19_test
```

## 19.1 把 key 比较拆成两层

开放寻址哈希表把元素直接放在槽数组中，查找时沿一个确定的槽序列逐个检查，这个过程叫探测（probe）。如果每检查一个槽都比较完整 key，一次查找可能要访问多个字符串。本章的表为每个槽另存一个控制字节，查找先比较控制字节，再比较 key。控制字节的取值约定如下。

```cpp file=kernels.hpp
// 控制字节：0..127 是满槽的 fingerprint，kEmpty 是空槽，kDeleted 是墓碑。
// 三类的最高位分别是 0、1、1，fingerprint 因此永远不等于 kEmpty 或 kDeleted。
inline constexpr std::uint8_t kEmpty = 0x80;
inline constexpr std::uint8_t kDeleted = 0xFE;
inline constexpr std::size_t kGroupWidth = 16;
```

满槽的控制字节是 key 哈希值的低 7 位。空槽是 `0x80`。删除留下的槽标记为墓碑（tombstone），值是 `0xFE`，19.3 节说明它为什么不能写回空槽。三类字节靠最高位区分，所以按 fingerprint 比较时空槽与墓碑不会被误认作满槽。16 个控制字节组成一组，一组正好占一个 128 位寄存器。

第一层比较允许假阳性（false positive），不允许漏报。同一个 key 的哈希值相同，fingerprint 也相同，所以目标所在的槽一定出现在候选中。不同的 key 也可能有相同的 fingerprint，这时完整比较把它排除。例如本章哈希函数下 `"apple"` 的 fingerprint 是 49，任何 fingerprint 为 49 的其他 key 都会成为它的候选。

候选的期望个数取决于哈希的分布。设一组中有 f 个满槽都不是目标，若它们的 fingerprint 在 0..127 上近似均匀且与查询 key 独立，每个槽误命中的概率约为 1/128，期望候选约为 f/128。负载 7/8 时一组平均有 14 个满槽，期望候选为 14/128 ≈ 0.109，至少出现一个假阳性的概率是 1 − (127/128)^14 ≈ 0.104。所以不含目标的组中约九成在第一层之后不需要任何完整比较。

这个估算是一个依赖哈希分布的模型。哈希的低位混合不足时，fingerprint 的分布会偏离均匀，或者在相关的 key 之间重复，候选数随之上升。FNV-1a 是一个例子。它每步做 `h = (h ^ byte) * prime`，乘法只把低位向高位传播，所以输出的低 7 位只由每个字节的低 7 位决定。字节 `0x61`（`'a'`）与 `0xE1` 只差最高位，单字节输入 `"a"` 与 `"\xE1"` 的 FNV-1a 值低 7 位都是 12。本章的 `hash_key` 在 FNV-1a 之后加了一步混合。

```cpp file=scalar.cpp
  // FNV-1a 的乘法只把低位向高位传播，低 7 位只由一个 128 状态的递推决定。
  // fingerprint 取的正是低 7 位，所以再用 splitmix64 的终结步骤把高位混回低位。
  h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9u;
  h = (h ^ (h >> 27)) * 0x94d049bb133111ebu;
  return h ^ (h >> 31);
```

右移再异或把高位拷贝到低位，乘法再把低位扩散到高位。第一次右移 30 位后，FNV-1a 值的 bit 30..36 进入低 7 位。第一次乘法让 bit 27..33 依赖 bit 0..33，而这些位已经混入了 bit 30..63，第二次右移 27 位把它们带回低 7 位，此后 FNV-1a 值的每一位都能影响 fingerprint。这个函数只用于教学：它固定、可复现，但不带随机种子，攻击者可以构造大量同组同 fingerprint 的 key。练习 `probe_stats` 在本表上实测候选数与 f/128 的比值。

## 19.2 组内候选：一次比较 16 个控制字节

第一层的核心操作是：给定一组控制字节和一个字节值，返回哪些位置相等。它与第 2 章的字节比较相同，只是输入固定为 16 字节，输出是每槽一位的 16 位位图。

```cpp file=kernels.hpp
// control 指向一组 16 个可读字节。返回 bit i = (control[i] == tag)。
// 查找时 tag 是 fingerprint（0..127），插入时也用 kDeleted 找墓碑。
using CandidatesFn = std::uint16_t(const std::uint8_t *control, std::uint8_t tag);
```

```cpp file=kernels.hpp
// control 指向一组 16 个可读字节。返回 bit i = (control[i] == kEmpty)。
using MatchEmptyFn = std::uint16_t(const std::uint8_t *control);
```

契约只读 `control[0..16)`。`tag` 可以是任意字节，表在查找时传 fingerprint，在插入时传 `kDeleted` 寻找墓碑。`match_empty` 等价于 `candidates(control, kEmpty)`，我们仍把它写成独立的函数，因为"本组有没有空槽"决定查找何时停止，19.3 节的不变量围绕它展开。

以一组控制字节为例：位置 0..7 依次是 12、`0x80`、49、`0xFE`、49、7、`0x80`、100，位置 8..15 都是 `0x80`。查找 `"apple"`（fingerprint 49）时 `candidates` 返回 `0x0014`，即 bit 2（`0x04`）加 bit 4（`0x10`），对应位置 2 与 4。`match_empty` 返回 `0xFF42`，即位置 1、6 与 8..15。`candidates(control, kDeleted)` 返回 `0x0008`。测试 `Ch19.CandidatesExample` 对每个后端检查这三个结果。

标量参考逐字节比较，把结果移到第 i 位。

```cpp file=scalar.cpp
std::uint16_t candidates_scalar(const std::uint8_t *control, std::uint8_t tag) {
  std::uint16_t m = 0;
  for (unsigned i = 0; i < kGroupWidth; ++i) {
    m |= static_cast<std::uint16_t>((control[i] == tag ? 1u : 0u) << i);
  }
  return m;
}
```

SSE2 是 x86-64 的基线，任何 x86-64 CPU 都能执行下面的版本。

```cpp file=x86.cpp
__attribute__((target("sse2"))) std::uint16_t candidates_sse2(const std::uint8_t *control,
                                                              std::uint8_t tag) {
  const __m128i g = _mm_loadu_si128(reinterpret_cast<const __m128i *>(control));
  const __m128i eq = _mm_cmpeq_epi8(g, _mm_set1_epi8(static_cast<char>(tag)));
  // eq 的每个字节是 0xFF 或 0x00，movemask 取每个字节的最高位，bit i 对应字节 i。
  return static_cast<std::uint16_t>(_mm_movemask_epi8(eq));
}
```

`_mm_loadu_si128` 读入 16 个控制字节，`_mm_cmpeq_epi8` 逐字节比较，相等的字节变为 `0xFF`。`_mm_movemask_epi8`（`pmovmskb`）收集 16 个字节的最高位，得到的整数正好是契约要求的位图。用上面的例子，`eq` 的字节 2 与 4 是 `0xFF`，`pmovmskb` 得 `0x0014`。查看本机 GCC 14.2 生成的代码，`_mm_set1_epi8` 展开为 `movd`、`punpcklbw`、`punpcklwd`、`pshufd` 四条指令，因为 SSE2 没有字节广播。

AVX-512BW 的比较直接写 mask 寄存器，AVX-512VL 让这种比较作用在 128 位寄存器上。

```cpp file=x86.cpp
__attribute__((target("avx512f,avx512bw,avx512vl"))) std::uint16_t
candidates_avx512vl(const std::uint8_t *control, std::uint8_t tag) {
  const __m128i g = _mm_loadu_si128(reinterpret_cast<const __m128i *>(control));
  // VL 让 BW 的字节比较作用在 128 位寄存器上，结果直接写进 mask 寄存器。
  return _mm_cmpeq_epi8_mask(g, _mm_set1_epi8(static_cast<char>(tag)));
}
```

`_mm_cmpeq_epi8_mask` 返回 `__mmask16`，bit i 对应字节 i，不需要 movemask。GCC 14.2 把整个函数编译为 `vpbroadcastb`、带内存操作数的 `vpcmpeqb`（目标是 `k0`）和 `kmovw` 三条指令。`group_ops_impls()` 用 `cpu::avx512vl()` 检查 F、BW 与 VL 后才加入它。SSE2 版本有 7 条指令，AVX-512VL 版本有 3 条，差别主要来自广播。我们没有测量它们在表中的快慢。表中每组还要做一次函数指针调用，有候选时还有完整 key 比较，单独比较这几条指令不能说明查找的快慢。

NEON 的比较结果是 `0xFF` / `0x00` 向量，要转成位图就得用第 2 章的转换函数。

```cpp file=neon.cpp
std::uint16_t candidates_neon(const std::uint8_t *control, std::uint8_t tag) {
  const uint8x16_t g = vld1q_u8(control);
  // vceqq_u8 给出 0xFF / 0x00 向量，movemask16 把它压成与 x86 相同的 16 位位图。
  return ch02::movemask16(vceqq_u8(g, vdupq_n_u8(tag)));
}
```

`vceqq_u8` 与 `_mm_cmpeq_epi8` 的结果相同。`movemask16` 给每个 lane 一个 2 的幂权重，两次 `vaddv_u8` 分别求出低 8 位与高 8 位。第 2 章的 `nibble_mask` 在这里同样可用，它只需一次 `vshrn` 加一次取 lane，得到每槽 4 位的 64 位 mask。代价落在消费者一侧。槽号要写成 `countr_zero(m) / 4`，清除最低候选要一次清掉 4 位，例如先与 `0x1111111111111111` 相与再逐位遍历（第 2 章 2.6 节）。

我们让 NEON 也返回 16 位紧凑位图，因为 `CandidatesFn` 是全部后端共用的函数指针类型，`Table` 的遍历循环只有一份。改用 `nibble_mask` 就要改契约的返回类型和位的含义，`Table` 也要随之有第二个版本。生产实现可以按后端把这两部分一起特化，19.4 节在 selection vector 上讨论同一个取舍。

| | SSE2 | AVX-512VL | NEON |
|---|---|---|---|
| 比较 | `_mm_cmpeq_epi8`，结果为向量 | `_mm_cmpeq_epi8_mask`，结果为 mask | `vceqq_u8`，结果为向量 |
| 转成 16 位位图 | `_mm_movemask_epi8` 一条指令 | 不需要 | `movemask16`（`vandq_u8` + 两次 `vaddv_u8`） |
| 每槽 4 位的替代 | 无 | 无 | `nibble_mask`，消费者按 4 位一槽遍历 |

表中最后一列说明 NEON 上"转成位图"这一步有可选的表示，选哪一种由消费者决定。

## 19.3 一个简化的哈希表

本节的表把 19.2 节的候选函数组合成完整的查找、插入与删除。它以 16 槽为一组，组数是 2 的幂。哈希值的低 7 位作 fingerprint，其余 57 位按组数取模得到起始组。

```cpp file=kernels.hpp
  // 低 7 位作 fingerprint，其余 57 位按组数取模选起始组。
  static std::uint8_t fingerprint_of(std::uint64_t h) {
    return static_cast<std::uint8_t>(h & 0x7F);
  }
  std::size_t start_group(std::uint64_t h) const { return (h >> 7) & (groups_ - 1); }
  std::size_t next_group(std::size_t g) const { return (g + 1) & (groups_ - 1); }
```

组数是 2 的幂，取模写成按位与。`next_group` 按组线性探测，最后一组之后回绕到第 0 组。例如表有 4 组时，`"apple"` 的哈希值是 `0xba8e799dceb3bcb1`，低 7 位是 49，`(h >> 7) & 3` 是 1，探测序列是第 1、2、3、0 组。同一个 key 的起始组随组数变化，表有 1024 组时 `"apple"` 的起始组是 889，测试 `Ch19.HashKeyExample` 核对这几个数。测试因此不依赖具体的哈希值，而用三个人为的哈希函数构造场景（见"测试"一节）。

### 不变量：查找何时可以停下

查找沿探测序列逐组检查。探测序列从起始组 `start_group(h)` 开始编号，起始组是第 0 组，`next_group` 给出下一组。我们希望遇到第一个含空槽的组就停下，这需要一条由插入维护的不变量：

> 若满槽 s 中的 key 为 k，s 位于 k 的探测序列的第 j 组，则该序列的第 0 至 j−1 组都没有空槽。

有了它，查找的正确性可以直接读出。查找 k 时，第 0 至 j−1 组没有空槽，停止条件都不成立，所以查找一定到达第 j 组。s 的控制字节等于 k 的 fingerprint，所以 s 在第 j 组的候选中，完整比较确认它。反过来，在某组看到空槽而没有找到 k，就说明 k 不在表中。

```cpp file=table.cpp
std::size_t Table::find_slot(std::string_view key) const {
  const std::uint64_t h = hash_(key);
  const std::uint8_t fp = fingerprint_of(h);
  std::size_t g = start_group(h);
  for (std::size_t step = 0; step < groups_; ++step) {
    const std::uint8_t *ctrl = group(g);
    // fingerprint 相同只是候选，完整比较 key 才能确认。
    for (std::uint16_t m = ops_.candidates(ctrl, fp); m != 0; m = clear_lowest(m)) {
      const std::size_t s = g * kGroupWidth + lowest(m);
      if (slots_[s].key == key) {
        return s;
      }
    }
    // 本组有空槽且未命中：插入沿同一序列走，key 若存在不会越过这个空槽。
    if (ops_.match_empty(ctrl) != 0) {
      return npos;
    }
    g = next_group(g);
  }
  return npos;
}
```

每组先取候选位图，用 `countr_zero` 逐个取出候选槽号，只对这些槽做 `std::string` 比较。全部候选比较完仍未命中时，再看本组有没有空槽。顺序不能颠倒：k 可能就在含空槽的这一组里。`step < groups_` 把探测限制在一圈之内。下文的负载上限保证表中总有空槽，所以循环总会在用完这个界之前返回。

测试 `Ch19.TombstoneChain` 构造了一个具体场景。它用一个对所有 key 都返回 5 的哈希函数，表有 4 组，所以每个 key 的起始组都是第 0 组，fingerprint 都是 5。插入 `key0` 至 `key29` 后，第 0 组装满 `key0` 至 `key15`，第 1 组装 `key16` 至 `key29` 并留 2 个空槽。再删除 `key0` 至 `key15`。此时查找 `key20`：第 0 组的 16 个控制字节都是 `0xFE`，候选位图为 0，也没有空槽，于是继续。第 1 组的候选位图是 `0x3FFF`，完整比较依次排除 `key16` 至 `key19`，在第 5 次比较时命中。

墓碑不能终止探测。删除 `key0` 时，如果把它的控制字节写回 `0x80`，第 0 组就有了空槽，对 `key20` 的查找会在第 0 组停下并报告不存在。`key20` 在插入时越过了第 0 组，因为那时第 0 组已满。墓碑保留"曾经有元素占据这里"的信息，它既不是候选，也不是停止条件。测试中把墓碑当作停止条件的变体在 `TombstoneChain`、`WrapAround` 与两个随机测试上失败。

### 插入：先确认不存在，再写入

插入要维护不变量，还要避免同一个 key 出现两次。插入沿与查找相同的探测序列逐组前进，每组依次做三步。

1. 比较候选。命中就更新 value 并返回 `false`。
2. 若还没有记下墓碑，用 `candidates(ctrl, kDeleted)` 记下本组的第一个墓碑。墓碑可以复用，但此时还不能写入。
3. 若本组有空槽，由不变量可知 k 不在表中，这时才写入：有墓碑就写墓碑，否则写本组的第一个空槽。本组没有空槽就进入下一组。

下面的代码是第 2 步与第 3 步的开头。

```cpp file=table.cpp
    // 只记住墓碑，不在这里写入：同一个 key 可能还在后面的组里。
    if (tomb == npos) {
      if (const std::uint16_t d = ops_.candidates(ctrl, kDeleted); d != 0) {
        tomb = g * kGroupWidth + lowest(d);
      }
    }
    if (const std::uint16_t e = ops_.match_empty(ctrl); e != 0) {
      // 到达空槽才确认 key 不存在。优先复用墓碑，它不增加 used_。
      std::size_t s = tomb;
```

`tomb` 初值为 `npos`，只在第一次遇到墓碑时赋值，所以它记下的是探测路径上最早的墓碑。`s = tomb` 之后的分支在 `s == npos` 时改用本组第一个空槽 `g * kGroupWidth + lowest(e)`，并让 `used_` 加 1。`used_` 已到上限时这一步先重建，见下一小节。

两种写入位置都维持不变量。墓碑所在的组不晚于停止的组，它之前的组都被越过，所以都没有空槽。写入停止组的空槽时，之前的组同样都没有空槽。空槽变成满槽只会减少空槽，其他 key 的条件不受影响。删除把满槽改为墓碑，不产生空槽，同样不破坏不变量。

还是 `TombstoneChain` 的场景：第 0 组全是墓碑，`key20` 在第 1 组。若插入在第 0 组看到墓碑就写入，`insert("key20", 2000)` 会在第 0 组造出第二个 `key20`。之后 `erase("key20")` 只删掉第一个，查找仍能找到旧的那个。测试检查这次插入返回 `false`、`size()` 仍为 14，删除后查找失败。把插入改成见墓碑即写入的变体在这个测试和两个随机测试上失败。

### 负载上限与重建

表记录两个计数：`size_` 是满槽数，`used_` 是满槽数加墓碑数。`max_used()` 是容量的 7/8，即每组 14 个槽。墓碑计入 `used_`，因为它和满槽一样不能终止探测。只数满槽的话，反复插入删除可能让所有空槽都变成墓碑，查找失败时就要绕表一圈。`used_ <= max_used()` 保证每张表至少有 1/8 的空槽。

只有写入空槽时 `used_` 才增加，复用墓碑不改变它。写入空槽前若 `used_ + 1` 超过上限，就重建。

```cpp file=table.cpp
          std::size_t groups = groups_;
          // 重建后满槽数不超过上限的一半。墓碑多而满槽少时组数不变，只清掉墓碑。
          while ((size_ + 1) * 2 > groups * kGroupWidth * 7 / 8) {
            groups *= 2;
          }
          rebuild(groups);
          place_fresh(h, Slot{std::string(key), value});
```

新组数是不小于当前组数、且满足"插入后的满槽数不超过上限一半"的最小 2 的幂。例如 8 组的表上限是 112，装满 112 个 key 后插入第 113 个：8 组时 `113 * 2 = 226 > 112`，16 组时 `226 > 224`，32 组时 `226 <= 448`，所以扩到 32 组，测试 `Ch19.NearlyFull` 检查这个结果。若墓碑占了大部分 `used_`，循环一次也不执行，重建只清掉墓碑。`rebuild` 把旧表的满槽逐个放进新表的第一个可用空槽。旧表中的 key 互不相同，新表没有墓碑，所以 `place_fresh` 只用 `match_empty`，不做任何 key 比较。

### 与生产实现的差别

这张表保留了控制字节、分组比较和墓碑不变量，没有复制 SwissTable（Abseil 的哈希表设计）生产实现的全部细节。以 Abseil 的 `raw_hash_set` 为例，它与本表至少有三处不同：(i) 探测可以从任意槽位开始读一组控制字节，控制数组末尾复制了开头的组宽减一个字节，使跨越末尾的一组仍能一次读入，(ii) 组间按三角数步长跳跃，(iii) 删除时若能证明该槽不会出现在任何探测序列的中途，就直接写回空槽。此外，生产代码会把比较内联进探测循环，fingerprint 的广播只做一次。本表通过函数指针调用候选函数，便于测试替换后端，代价是每组一次间接调用和一次广播。

## 19.4 Selection vector 的三种输出

数据库执行过滤（例如 `WHERE a < 5`）时，输出的是"哪些行满足条件"。这个结果称为 selection vector，常见三种表示：(i) 位图，每行一位，(ii) 行号列表，按递增顺序列出被选行，(iii) 直接压缩记录，把被选行需要的列复制到连续数组。下表设共 n 行、选中 k 行，行号与列值都是 4 字节。

| 表示 | 大小 | 适合的下游 |
|---|---|---|
| 位图 | 约 n / 8 字节，只取决于 n | 与其他条件的位图做 AND/OR |
| 行号列表 | 4k 字节 | 选择率低、只需访问少数行 |
| 压缩记录 | 每列 4k 字节 | 之后还要对每行做大量计算的密集算子 |

从表中可以读出两种紧凑表示的分界：4k < n / 8 即 k / n < 1/32 时行号列表比位图短，例如 n = 2^20 行时，选中不到 32768 行。压缩记录每列与行号列表一样大，但下游算子可以连续读取，不再按行号间接访问。

本节的契约用一个函数产生三种表示，以便测试互相对照。

```cpp file=kernels.hpp
enum class Representation { bitmap, indices, values };

// 只有 rep 对应的字段被填写，其余两个为空。
struct Selection {
  // bitmap[i / 64] 的 bit i % 64 为 1 表示第 i 行被选中。共 ceil(n / 64) 个字，第 n 位及之后为 0。
  std::vector<std::uint64_t> bitmap;
  // 被选行号，递增。
  std::vector<std::uint32_t> indices;
  // 被选行的值，按行号顺序压缩存放。
  std::vector<std::int32_t> values;
};
```

例如列 `{7, 2, 9, 1, 5, 3}` 与 `bound = 5`，被选的是第 1、3、5 行。位图只有一个字，值为 `0b101010 = 0x2A`。行号列表是 `{1, 3, 5}`。压缩值是 `{2, 1, 3}`。位图的大小只取决于 n，另外两种的大小取决于数据，这是三者在内存分配上的差别。测试 `Ch19.SelectLtExample` 检查这三种结果。

标量参考从第 i 行扫到末尾，AVX-512 版本也用它处理尾部。

```cpp file=scalar.cpp
void select_lt_from(std::span<const std::int32_t> column, std::int32_t bound, Representation rep,
                    std::size_t i, Selection &out) {
  for (; i < column.size(); ++i) {
    if (column[i] >= bound) {
      continue;
    }
    switch (rep) {
    case Representation::bitmap:
      out.bitmap[i / 64] |= std::uint64_t{1} << (i % 64);
      break;
    case Representation::indices:
      out.indices.push_back(static_cast<std::uint32_t>(i));
      break;
    case Representation::values:
      out.values.push_back(column[i]);
      break;
    }
  }
}
```

### AVX-512：mask 与 compress

AVX-512 的比较结果本身就是位图的一段，compress 直接产生另外两种表示。32 位元素的比较与 compress 都属于 AVX-512F。

```cpp file=x86.cpp
  if (rep == Representation::bitmap) {
    out.bitmap.assign((n + 63) / 64, 0);
    for (; n - i >= 16; i += 16) {
      const __mmask16 m = _mm512_cmplt_epi32_mask(_mm512_loadu_si512(p + i), b);
      // i 是 16 的倍数，16 位 mask 整段落在同一个 64 位字中。
      out.bitmap[i / 64] |= std::uint64_t{_cvtmask16_u32(m)} << (i % 64);
    }
```

每块 16 行，`_mm512_cmplt_epi32_mask` 做有符号比较，得到 `__mmask16`。`i` 是 16 的倍数，所以 `i % 64` 只取 0、16、32、48，16 位 mask 不会跨字。例如 `i = 48` 的块落在第 0 个字的 bit 48..63，`i = 64` 的块落在第 1 个字的 bit 0..15。

```cpp file=x86.cpp
    for (; n - i >= 16; i += 16) {
      const __m512i x = _mm512_loadu_si512(p + i);
      const __mmask16 m = _mm512_cmplt_epi32_mask(x, b);
      // 只写 popcount(m) 个元素，k <= i，写入范围在 [0, n) 内。
      _mm512_mask_compressstoreu_epi32(dst + k, m, indices ? rowid : x);
      k += static_cast<std::size_t>(std::popcount(_cvtmask16_u32(m)));
      rowid = _mm512_add_epi32(rowid, step);
    }
```

行号与压缩值共用一个循环，区别只在 compress 的源向量：行号取 `rowid`，它的 lane j 是 `i + j`，压缩值取输入 `x`。输出数组先 `resize(n)`，循环后截到 k。第 7 章 7.3 节用同一条 `_mm512_mask_compressstoreu_epi32` 写行号。每块写入 `[k, k + popcount(m))`，由 `k <= i` 可知它落在 `[0, i + 16)` 内，论证与第 5 章 5.3 节相同。

### NEON：保留向量布尔值

本章没有给出 NEON 版的 `select_lt`，`select_lt_impls()` 在 AArch64 上只有标量参考。NEON 的 `vcltq_s32` 一次比较 4 行，结果是 4 个全 0 或全 1 的 32 位 lane。生成位图要先把四个比较结果收窄成 16 个字节，再调用 `movemask16`。生成行号要按 4 行一组取出 4 位 mask，再查一张 16 行的 lane 号表，与第 5 章的查表 compress 相同。两条路都要先把向量布尔值压成标量位图。

如果下游只是对选中行求和，NEON 可以完全跳过这一步：把比较结果与 payload 按位与，未选中的 lane 变成 0，再直接累加。AVX-512 的对应做法是让 mask 直接控制 load 或加法。所以统一的 API 不应强迫每个后端在每一步都转成同一种紧凑位图。本章的 `Selection` 为了测试选用了三种固定表示，练习 `selection_vectors` 让下游消费者自己决定中间表示。

### NULL 与三值逻辑

本章的实验限定列中没有 NULL。有 NULL 时，有效性位图（validity bitmap）必须进入过滤逻辑，因为 SQL 的比较是三值的。取列 `{3, NULL, 7}` 与条件 `a < 5`，三行的结果依次是 TRUE、UNKNOWN、FALSE，`WHERE` 只保留 TRUE，选中第 0 行。条件 `NOT (a < 5)` 的结果是 FALSE、UNKNOWN、TRUE，只选中第 2 行，第 1 行两边都不在。

用位图表示时，有效性位图是 `0b101`。NULL 行在数据数组中存的是任意值，设为 0，原始比较位图就是 `0b011`。`a < 5` 的结果是 `valid & lt = 0b001`。`NOT (a < 5)` 的结果是 `valid & ~lt = 0b100`。直接对前一个结果取反得 `~0b001 = 0b110`，它错误地选中了 NULL 行。二值逻辑中取反与求补集相同，三值逻辑中不同。

## 测试

`test.cpp` 分三部分。每个测试遍历 `group_ops_impls()` 或 `select_lt_impls()`，与按定义计算的结果对照。

- 候选函数：`CandidatesExample` 检查 19.2 节手算的控制组。`CandidatesRandomGroupsAllFingerprints` 生成 200 个随机控制组，满槽的 fingerprint 只取 0..15，使同一值在组内重复。对每组检查全部 128 个 fingerprint 以及 `kEmpty`、`kDeleted`，并检查 fingerprint 的结果与空槽、墓碑的位置不相交。`CandidatesSpecialGroups` 覆盖全空、全墓碑、全满与交错的组。`GroupGuardPage` 把控制组放在保护页之前，读超过 16 字节就会段错误。
- 哈希表的边界场景：三个人为的哈希函数构造这些场景。`same_hash` 让所有 key 同组同 fingerprint，用于 `CollidingKeys` 与 `TombstoneChain`。`last_group_hash` 让起始组总是最后一组，`WrapAround` 检查回绕。`split_hash` 让墓碑落在其他 key 探测不到的组，`RebuildDropsTombstones` 检查 `used_` 到达上限时原地重建并丢弃墓碑。`NearlyFull` 把 8 组的表装到上限 112，检查不扩容、1000 次查找失败都能终止，第 113 个 key 触发扩容。`ReinsertAfterErase` 反复插入、删除、重新插入同一批 key。
- 哈希表的随机对照：两个随机测试各做 10000 次操作，与 `std::unordered_map` 对照返回值和大小，其中一个用只有 10 位有效的弱哈希制造大量碰撞。两类哈希表测试结束时都调用 `invariants_hold()`，它逐槽检查 19.3 节的不变量、fingerprint 与计数。
- selection：`SelectLtExample` 检查 19.4 节手算的六行例子。`SelectLtRepresentations` 取长度 0、1、15、16、17、63、64、65、100、1000、4099，列值在 [0, 1000) 中均匀分布，`bound` 取 0、10、100、500、1000，对应选择率约 0%、1%、10%、50%、100%。位图用第 2 章的 `emit_positions` 转回行号再比较，越过第 n 位的置位也会被发现。`SelectLtSigned` 用 `INT_MIN`、-1、0、1、`INT_MAX` 检查有符号比较。

```sh
./build/release/labs/19_hash_selection/ch19_test --gtest_filter='Ch19.*'
```

NEON 实现已在 qemu 下验证正确性。qemu 的运行时间不反映任何真实 CPU 的性能。

## 练习

#### 练习 `selection_vectors`（推荐）

在 `exercises.cpp` 中实现 `sum_where_lt_scalar` 与本机的原生版本。函数对 `column[i] < bound` 的行求 `payload[i]` 之和，中间结果按 `rep` 表示：`bitmap` 与 `indices` 先生成选择结果，再由消费者读 `payload`，`values` 在过滤时把选中行的 `payload` 压缩到连续数组，消费者只读这个数组。和用 `int64_t` 累加，测试中的 `payload` 取全范围的 `int32_t`。

AVX-512 的三个消费者可以分别这样写。位图：取出 16 位一段作 mask，用 `_mm512_maskz_loadu_epi32` 只读被选行，再用 `_mm512_cvtepi32_epi64` 拓宽两半后累加。行号：用 `_mm512_i32gather_epi32` 按行号读 `payload`。压缩值：用列上的比较 mask 对 `payload` 做 `_mm512_mask_compressstoreu_epi32`，再连续求和。NEON 上可以对三种 `rep` 都保留向量布尔值，用 `vandq_s32` 与 `vpadalq_s32` 累加，也可以按 19.4 节描述的方法显式生成位图或行号，再比较两种写法的代码量。测试 `Ch19Exercise.SumWhereLt` 检查全部长度、选择率与表示。完成后可以自己写一个基准，在 1%、10%、50%、100% 选择率下分别测"只生成选择结果"与"生成并消费"的时间。

#### 练习 `probe_stats`（实践）

实现 `Table::find_counted`。它与 `find` 的结果相同，并把本次查找访问的组数、这些组中的满槽数、候选数与完整 key 比较次数加到 `stats` 上。测试 `Ch19Exercise.ProbeStats` 向默认表插入 10000 个 key，表扩到 1024 组，负载约 0.61。随后查找 20000 个不存在的 key，此时每个候选都是假阳性，测试要求完整比较次数等于候选数，并要求 128 × 候选数 / 满槽数落在 0.85 至 1.15 之间。我们完成这个练习时测得这个比值约为 1.00，平均每次查找访问约 1.04 组。再做两个对照。(i) 把哈希函数换成 `hash_key(key) & ~std::uint64_t{0x78}`，fingerprint 只剩 0..7 共 8 种取值，先预测比值再测量。(ii) 换成测试中的 `weak_hash`，它只保留 10 位，起始组只有 8 种。解释为什么 (ii) 的比值仍接近 1，平均访问组数却大幅上升。作为核对，我们测得 (i) 的比值约为 15.9，(ii) 的比值约为 1.00，平均每次查找访问约 620 组。

#### 练习 `tombstone_stop`（思考）

墓碑为什么不能像空槽一样终止探测。追问：如果被删除的槽所在的组本身还有空槽，删除可以直接写空槽，为什么。

答案：墓碑表示曾有元素占据这个位置，后面的组可能仍有沿原探测序列插入的 key，插入它们时这一组没有空槽，所以它们越过了这一组。只有空槽能在插入不变量下证明搜索可以结束。若被删槽所在的组 G 已经有空槽，表中没有哪个 key 的探测路径越过 G，因为不变量要求被越过的组没有空槽。G 中的 key 在停下之前已经比较过全部候选，所以写回空槽不影响任何查找。

#### 练习 `selection_cost`（思考）

只测生成 selection vector 的速度，可能漏掉什么成本。

答案：下游消费者读取行号、按行号间接 gather、复制选中记录，以及这些访问的缓存行为，都可能主导总时间。生成更快的中间表示可能让后续步骤更慢。例如位图的大小只取决于行数，生成时不写行号，但按置位逐个读取 payload 的消费者对每个被选行都要做一次 `countr_zero` 与一次标量读取。应当比较从过滤到消费的整条算子链。

## 本章 intrinsic

| 操作 | x86 | NEON |
|---|---|---|
| 读一组控制字节 | `_mm_loadu_si128` | `vld1q_u8` |
| 广播 tag | `_mm_set1_epi8` | `vdupq_n_u8` |
| 字节相等比较 | `_mm_cmpeq_epi8`（SSE2，结果为向量）、`_mm_cmpeq_epi8_mask`（AVX-512VL+BW，结果为 mask） | `vceqq_u8`（结果为向量） |
| 向量转 16 位位图 | `_mm_movemask_epi8` | `ch02::movemask16`、`ch02::nibble_mask` |
| 32 位有符号比较 | `_mm512_cmplt_epi32_mask` | `vcltq_s32` |
| mask 转整数 | `_cvtmask16_u32` | 无 |
| 压缩写出 | `_mm512_mask_compressstoreu_epi32` | 查表 + `vqtbl1q_u8` |
| 行号递增 | `_mm512_setr_epi32`、`_mm512_add_epi32` | `vaddq_u32` |

NEON 一列从 `vcltq_s32` 起的各行属于练习中可选的写法，本章的 NEON 代码只用到前四行，其中 `ch02::nibble_mask` 是 19.2 节讨论过而未采用的替代。

## 延伸阅读

- [Abseil: Swiss Tables Design Notes](https://abseil.io/about/design/swisstables)：H1 / H2 的划分、按组比较 fingerprint 与墓碑的作用。正文的表沿用了 57 位与 7 位的划分。
- [Abseil `raw_hash_set.h`](https://github.com/abseil/abseil-cpp/blob/master/absl/container/internal/raw_hash_set.h)：文件开头的注释描述了三角数探测序列、控制数组末尾的复制字节，以及删除时何时可以写回空槽。
- Matt Kulukundis，"Designing a Fast, Efficient, Cache-friendly Hash Table, Step by Step"，CppCon 2017：逐步推导出 SwissTable 设计的讲座。
- P. Boncz, M. Zukowski, N. Nes，"MonetDB/X100: Hyper-Pipelining Query Execution"，CIDR 2005：向量化执行引擎的代表工作，算子之间用 selection vector 传递过滤结果。
- O. Polychroniou, A. Raghavan, K. A. Ross，"Rethinking SIMD Vectorization for In-Memory Databases"，SIGMOD 2015：用 SIMD 实现选择、哈希表探测与分区，讨论了 gather 与 compress 的代价。
- [Intel Intrinsics Guide](https://www.intel.com/content/www/us/en/docs/intrinsics-guide/index.html) 与 [Arm Neon Intrinsics Reference](https://developer.arm.com/architectures/instruction-sets/intrinsics/)：查本章 intrinsic 的操作定义与所需扩展。
