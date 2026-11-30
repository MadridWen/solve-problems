# solve-problems

[简体中文](README-zh.md)

This project explores problems in mathematics and theoretical computer science with the help of AI, out of curiosity and for fun.

**All proofs currently in this repository were developed with AI assistance. None have been verified by a human. They are provided for reference only.**

## Lean verification

**02 · Shortest subset-avoiding words in cyclic automata** has a Lean formalization. Lean 4.19.0 with mathlib v4.19.0 checked all 46 named theorems and 3 examples with warnings treated as errors. An axiom audit of all 46 theorems found only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` proof placeholders. [Lean source](02-循环自动机的最短子集避开词/ShortestAvoidingWords.lean)

The formalization covers sections 2 and 3 of the written proof. It shows that the backward scan detects avoidance, that the order of legal greedy deletions within a phase does not affect the result, and that the first phase to clear the forbidden set gives a shortest avoiding word. If that phase is reached after $T$ rotations, the shortest length is $|F|+T$, where $F$ is the forbidden set. Every shortest word maps the full state set onto the complement of $F$. The residue-class criterion, the sharp $kn$ bound, the priority-queue algorithm and the single-merge closed form in sections 4–6 remain outside the Lean formalization. [Written proof](02-循环自动机的最短子集避开词/proof.md)

**14 · Nonattacking rooks on triangular and hexagonal boards.** Lean 4.35.0-rc2 checked the maximum rook count, the explicit construction and equality of the finite symmetry-class counts for every radius. The proof distinguishes free grid congruence from symmetries fixing the center. [Lean source](14-三角棋盘与六角棋盘的无攻击车摆法/RookBoards.lean) · [Verification instructions](14-三角棋盘与六角棋盘的无攻击车摆法/README.md)

**15 · Binary valuation of central dice totals.** Lean 4.35.0-rc2 and mathlib verified the classification for every positive face count and every even number of dice, including the empty roll. The main theorem counts ordered rolls directly. Its axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`. [Lean source](15-掷骰子中央和的二进制整除规律/lean/Dice.lean)

Entries 01, 03, 04, 05 and 06 currently contain no Lean files. Entry 06 includes separate [Z3 checks](06-两步长取石博弈的首次得分分歧/verify_induction.smt2).
