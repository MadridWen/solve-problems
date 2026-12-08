# solve-problems

[简体中文](README-zh.md)

A collection of proofs, computational experiments, and Lean formalizations exploring questions in mathematics and theoretical computer science.

**All proofs were developed with AI assistance and have not been reviewed by a human. They are provided for reference only.**

<details>
<summary>Browse all 18 entries and their Lean verification scope</summary>

| Problem | What Lean verifies |
| --- | --- |
| [01 · Tribonacci densities](01-Tribonacci词加法复杂度的自然密度/) | Reset word and exact weights for the 76-state table |
| [02 · Avoiding words in cyclic automata](02-循环自动机的最短子集避开词/) | Greedy optimality for a cyclic shift and single-state merges |
| [03 · Pseudopalindromic prefixes](03-伪回文前缀的字符串吸引子猜想/) | A length-36 counterexample with minimum attractor size 5 |
| [04 · Interval covers](04-有限区间的无模2同余覆盖/) | Exact covers for every n ≥ 17 with distinct moduli ≥ 3 |
| [05 · Nine-path forest burning](05-九路径森林燃烧猜想/) | Packing obstruction, induction, subset sums, and shared certificates for parts of the finite checks |
| [06 · Two-move scoring game](06-两步长取石博弈的首次得分分歧/) | First-disagreement classification for 0 < a < b ≤ 2a |
| [07 · Horner automata](07-Horner自动机的二进制串分离/) | Collision witnesses and shortest lengths for M = 2–6 |
| [08 · Ternary edit codes](08-最多能选多少个相距六步的三元字符串/) | Eight-word lower bound. The upper bound uses C++ |
| [09 · Suffix-deletion game](09-删后缀游戏的自动机状态下界/README-en.md) | A 2ⁿ DFA state lower bound for a binary rule family |
| [10 · Prefix reversals](10-三色纸牌前缀翻转的最坏步数/) | Exact diameter for decks with a strict majority |
| [11 · Mersenne moduli](11-Erdős–Straus猜想的梅森模数覆盖/) | Residue criterion and the first missed prime, 79 |
| [12 · Lonely runners](12-孤独跑者猜想中删去两个速度的精确距离/) | Four line-segment extrema and global optima for two deletion cases |
| [13 · Three-row tilings](13-三行棋盘上恰有两个四砖交点的铺法/) | Block words counted up to reversal. The geometry is proved on paper |
| [14 · Nonattacking rooks](14-三角棋盘与六角棋盘的无攻击车摆法/) | Identical optimal placements and equal symmetry-class counts in the coordinate model |
| [15 · Central dice totals](15-掷骰子中央和的二进制整除规律/) | 2-adic valuation classification for ordered rolls of an even number of dice, for every face count |
| [16 · Ten elementary open problems](16-十个初等数学开放问题的部分结果/) | Partial results with a scope table for all ten chapters |
| [17 · Sierpiński fractions](17-谢尔宾斯基分数猜想的最小分母判据/) | Smallest-first-denominator criterion for n ≥ 6 with n ≡ 1 (mod 5) |
| [18 · Squarefree numbers and powers of two](18-平方自由数与二的幂/) | Order lifting at odd primes, finite residue avoidance via CRT, and the sharp exponent bound 9 for seven prime squares |

</details>

## Lean verification

<details>
<summary>Local verification commands</summary>

With elan and Python 3 installed, run these commands from the repository root to check entries 01 and 03–13.

```sh
(cd '15-掷骰子中央和的二进制整除规律/lean' && lake exe cache get)
python3 scripts/check_lean_supplements.py
```

Entry 02 gives its Lean 4.19.0 command in the [source header](02-循环自动机的最短子集避开词/ShortestAvoidingWords.lean). Entries 14–18 give their commands in their own READMEs.

</details>
