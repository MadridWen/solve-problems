# solve-problems

[简体中文](README-zh.md)

This project explores problems in mathematics and theoretical computer science with the help of AI, out of curiosity and for fun.

**All proofs currently in this repository were developed with AI assistance. None have been verified by a human. They are provided for reference only.**

## Lean verification

**02 · Shortest subset-avoiding words in cyclic automata** has a Lean formalization. Lean 4.19.0 with mathlib v4.19.0 checked all 46 named theorems and 3 examples with warnings treated as errors. An axiom audit of all 46 theorems found only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` proof placeholders. [Lean source](02-循环自动机的最短子集避开词/ShortestAvoidingWords.lean)

The formalization covers sections 2 and 3 of the written proof. It shows that the backward scan detects avoidance, that the order of legal greedy deletions within a phase does not affect the result, and that the first phase to clear the forbidden set gives a shortest avoiding word. If that phase is reached after $T$ rotations, the shortest length is $|F|+T$, where $F$ is the forbidden set. Every shortest word maps the full state set onto the complement of $F$. The residue-class criterion, the sharp $kn$ bound, the priority-queue algorithm and the single-merge closed form in sections 4–6 remain outside the Lean formalization. [Written proof](02-循环自动机的最短子集避开词/proof.md)

**14 · Nonattacking rooks on triangular and hexagonal boards.** Lean 4.35.0-rc2 checked the maximum rook count, the explicit construction and equality of the finite symmetry-class counts for every radius. The proof distinguishes free grid congruence from symmetries fixing the center. [Lean source](14-三角棋盘与六角棋盘的无攻击车摆法/RookBoards.lean) · [Verification instructions](14-三角棋盘与六角棋盘的无攻击车摆法/README.md)

**15 · Binary valuation of central dice totals.** Lean 4.35.0-rc2 and mathlib verified the classification for every positive face count and every even number of dice, including the empty roll. The main theorem counts ordered rolls directly. Its axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`. [Lean source](15-掷骰子中央和的二进制整除规律/lean/Dice.lean)

### Verification scope of the other twelve entries

| Entry | Checked by Lean | Scope |
| --- | --- | --- |
| [01 · Tribonacci densities](01-Tribonacci词加法复杂度的自然密度/TribonacciCertificate.lean) | Reset word, normalized eigenvector and exact output weights for the specified 76-state table. | The construction from the infinite word and convergence to natural densities are outside this file. |
| [03 · Pseudopalindromic prefixes](03-伪回文前缀的字符串吸引子猜想/PseudopalindromeAttractor.lean) | Five minimal closures produce the length-36 counterexample, whose minimum attractor size is exactly five. | The shortest-counterexample search and the number of counterexamples at length 36 use Python. |
| [04 · Interval covers](04-有限区间的无模2同余覆盖/IntervalCovers.lean) | Exact one-based covers for all n ≥ 17, with distinct moduli ≥ 3 and at least two hits per rule. For n ≥ 114 every modulus can be a multiple of three. | Lean checks 363 base covers from the original JSON and proves the induction. |
| [05 · Nine-path forests](05-九路径森林燃烧猜想/NinePaths.lean) | The 29 odd capacities cannot pack five lengths of 77 and four of 114. All square instances with nine lengths ≥ 78 reduce to critical cases in rounds 27 through 36. | The reduction assumes the critical cases are packable. Graph-burning equivalence and the large searches are outside this file. |
| [06 · Two-move scoring game](06-两步长取石博弈的首次得分分歧/ScoringGame.lean) | All four tie-break preferences, the first disagreement and its exact scores, including the no-disagreement divisibility case, for 0 < a < b ≤ 2a. | The separate published result for b > 2a lies outside this file. |
| [07 · Horner automata](07-Horner自动机的二进制串分离/HornerCollision.lean) | The common-start criterion, 12 collision witnesses, and exact shortest lengths for M=2 through 6. | For larger M this file supplies witnesses only. The asymptotic bounds are outside it. |
| [08 · Ternary edit codes](08-最多能选多少个相距六步的三元字符串/TernaryEditCode.lean) | Eight distinct words of length at most eight have pairwise edit distance at least six, for arbitrary-position insertions, deletions and substitutions. | The matching upper bound uses the original C++ clique search. |
| [09 · Suffix-deletion game](09-删后缀游戏的自动机状态下界/SuffixStateLowerBound.lean) | For every positive n, n rules of length n require at least 2ⁿ DFA states. This rules out polynomial bounds in either rule-size measure. | The separate upper-bound construction for arbitrary finite rule sets is outside the file. |
| [10 · Prefix reversals](10-三色纸牌前缀翻转的最坏步数/PrefixReversal.lean) | Exact strict-majority diameter 2r for any alphabet, where r counts nonmajority cards, the common-suffix lemma, and three explicit paths at lengths 14–16. | The three paths’ minimality and the full diameters at these lengths use the original searches. |
| [11 · Mersenne moduli](11-Erdős–Straus猜想的梅森模数覆盖/MersenneFractions.lean) | Unit-fraction construction with positive denominators, residue criterion, reduction to exponents 2, 4 or odd primes, and proof that 79 is the first prime missed by the entire family. | The prime-density formula is outside this file. |
| [12 · Lonely runners](12-孤独跑者猜想中删去两个速度的精确距离/FareyCells.lean) | Four local Farey extrema, the global optimum after deleting the two largest speeds, and the exact optimum 1/5 after deleting 3 and 7 from 1 through 8. | The arbitrary two-deletion formula and its equality classification are only partially formalized. |
| [13 · Three-row tilings](13-三行棋盘上恰有两个四砖交点的铺法/TilingWords.lean) | Exact count of reversal classes of block words with one HH junction for every width, the token-count recurrence and the sign correction. | The geometric correspondence between board tilings and block words is in the written proof. |

These standalone files use entry 15’s pinned Lean 4.35.0-rc2 and mathlib. With elan and Python 3 installed, run the following from the repository root. The script treats Lean compiler warnings as errors and replays each new module with `leanchecker`.

```sh
(cd '15-掷骰子中央和的二进制整除规律/lean' && lake exe cache get)
python3 scripts/check_lean_supplements.py
```

To check only entries 04 and 06, run `python3 scripts/check_lean_supplements.py 04 06`. Entry 06 also retains its independent [Z3 checks](06-两步长取石博弈的首次得分分歧/verify_induction.smt2).
