# solve-problems

[简体中文](README-zh.md)

A collection of proofs, computational experiments, and Lean formalizations exploring questions in mathematics and theoretical computer science.

**All proofs were developed with AI assistance and have not been reviewed by a human. They are provided for reference only.**

<details>
<summary>Browse entries 01–18 and their Lean verification scope</summary>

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

## Problems 19–23

| Problem | Lean verification scope |
| --- | --- |
| [19 · Four-tile crossings on six-row boards](19-六行棋盘上的长方砖与四砖交点/) | From geometric placements and crossing counts to every coefficient of Mathar’s Conjectures 21, 22, 32, 33 and the corrected total in Conjecture 31. |
| [20 · Rectangular tiles on seven-row boards](20-七行棋盘上的长方砖铺法/) | From individual tile placements to orbit representatives, the all-width closed formula and the coefficient recurrence of Mathar’s Conjecture 34. The refinement by crossing number has a written proof and Python checks. |
| [21 · Cutting a regular hexagon into three pieces](21-正六边形分成三块的最小面积差/README-en.md) | Constructs legal triples with the conjectured gap for every integer side length $n\ge2$, and proves a uniform upper bound. Exact minimality assumes the paper’s classification and lower bounds for arbitrary cuts. |
| [22 · Odd greedy Egyptian fractions](22-奇分母贪心猜想的三项展开/README-en.md) | Three-step congruence for reduced odd numerators greater than one, fixed-horizon periodicity, and relative density $7/10$ for numerator three. General termination remains open. |
| [23 · Eventual Node-Kayles periods on trees](23-树上Node-Kayles博弈的最终周期/README-en.md) | Path mex recurrence at every length, least period 34 and sharp onsets 47 and 308 for two explicit cores, and the finite-window induction. The full enumeration of 2,278 rooted trees uses Python. |

With Lean 4.19.0 (or elan) and Python 3, run the following command from the repository root. It rebuilds the proof modules, replays their declarations in a fresh kernel environment and checks the axiom dependencies of each theorem. Each chapter also contains the original Python verifier. Entry 19’s Python verifier uses SymPy.

```sh
python3 scripts/lean_19_23/check.py
```

## Problem 24

[Faults in both directions on strips of height twice the bar length](24-双倍砖长棋盘的横竖贯通缝/README-en.md) · Minimum width, equality cases and joint counts. Written proof and Python checks on 114 board sizes.

## Problem 25

[Sharp convergence in i-Mark](25-i-Mark取石游戏的最优收敛步数/README-en.md) · The restricted seeds in Nivasch and Rubinstein’s §6 converge in 23 steps, and 22 can fail. Lean checks the arithmetic argument for k ≥ 10. Python checks small starts and sharpness.

## Problems 26–27

Two experimental bounds from Table 1 of Nivasch and Rubinstein, both sharp. [Lean proofs and Python checks](scripts/imark_26_27/) cover both games.

| Game | First offset guaranteed correct |
| --- | ---: |
| [26 · Subtract 2, divide by 2 or 3](26-减二或除以二三的14步收敛/README-en.md) | 14 |
| [27 · Subtract 2, divide by 3 or 4](27-减二或除以三四的18步收敛/README-en.md) | 18 |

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
