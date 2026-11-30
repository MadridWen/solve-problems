# An automaton state lower bound for word subtraction games

[简体中文](README.md) · [Full proof in Chinese](proof.md)

Two players take turns deleting a suffix from a binary string. The suffix they delete must be in a fixed rule set. A player who has no legal move loses. Can a machine that reads the string once from left to right decide if the first player wins, using only a polynomial number of states?

In *Word Subtraction Games* (November 4, 2026 version), Yusuke Inoue and Hiroki Inazu pose this question as **Problem 2.1**. They ask about polynomial bounds both in the maximum rule length $\ell$ and in the sum $m$ of the rule lengths. [arXiv](https://arxiv.org/abs/2611.09157) · [Problem 2.1 on page 21 of the PDF](https://arxiv.cnoctave.top/pdf/2611.09157)

**Both polynomial bounds fail over a binary alphabet.** For each $n\ge 1$, use $n$ rules of length $n$: the all-zero word and each word with exactly one 1 in a nonfinal position. The rules have total length $n^2$, yet every deterministic finite automaton that recognizes the winning positions needs at least $2^n$ states. This answers both polynomial-bound questions for every fixed alphabet with at least two symbols. The unary case mentioned in the preprint is outside the scope of this proof.

The construction encodes any vector $x\in\{0,1\}^n$ into a binary word $w_x$. Appending $r$ zeros makes the first player win exactly when $x_r=1$, with coordinates numbered from 0 to $n-1$. Any two distinct vectors have different answers for at least one common continuation. Therefore their words must reach distinct states. The proof also gives a general upper bound of $(m+1)2^\ell$ states.

Run `python3 verify.py` to check the witness construction for $1\le n\le 10$ by computing the outcomes directly from the legal moves. The run with `--max-n 12` verified 8,190 witnesses and 90,114 outcomes. The mathematical argument covers every $n$. This work was prepared with AI assistance and has not been independently reviewed by a human.
