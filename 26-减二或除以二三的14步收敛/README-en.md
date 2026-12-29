# 26 · Subtract 2, divide by 2 or 3

[中文](README.md) · [Lean](../scripts/imark_26_27/TwoStones.lean) · [Python](../scripts/imark_26_27/check_two.py)

From a heap subtract two stones or divide a positive heap exactly by 2 or 3. The player unable to move loses. How long can an incorrect pair of initial guesses affect the computation of the Grundy sequence?

**The sharp bound is 14.** This proves the experimental bound in the $S=\{2\},D=\{2,3\}$ row of Table 1 in Nivasch and Rubinstein, [A convergence technique for the game i-Mark](https://arxiv.org/pdf/2503.23196#page=8), where the proof column is blank.

## Conventions

Write $G(n)$ for the mex (least missing nonnegative integer) of the legal follower values. Call a position P if its value is zero, and N otherwise. P means that all followers are N. At any start $s\ge0$, choose two nonnegative integers $H(s),H(s+1)$. Following §2, for $n\ge s+2$ put

$$
H(n)=\operatorname{mex}\bigl(\{H(n-2)\}\cup\{G(n/d):d\in D,\ d\mid n\}\bigr).
$$

Division always uses true values. The paper permits guesses up to the respective move counts. Our upper bound allows arbitrary natural numbers. Offset $i$ means position $s+i$. Agreement on two adjacent entries is permanent, and the true seed reproduces $G$.

## Proof

Separate the two parities. Mark a positive index if a legal division leads to P. At a marked index every trial value is positive. If the next index of the same parity is unmarked, all its follower values are positive and its trial value is zero. This forces permanent agreement along that parity. Thus any window of computed entries ending in disagreement cannot contain a marked index followed by an unmarked one of the same parity.

For either $D=\{2,3\}$ or $D=\{3,4\}$ the odd P positions are exactly $1\bmod4$. Induct from 1. Subtracting 2 and dividing by 3 when legal both swap the odd residue classes modulo 4. Thus the odd marked positions are exactly $3\bmod12$. Among seven consecutive odd indices the first six contain a mark, followed by an unmarked index.

For $D=\{2,3\}$ take seven consecutive even indices. The first four contain $p\equiv2\pmod8$, marked because $p/2\equiv1\pmod4$. If no mark disappears, then $p+2,p+4,p+6$ are all marked. But $(p+4)/2$ is an odd N position, so $3\mid p+4$. Neither neighbor can divide by 3. Hence $(p+2)/2$ and $(p+6)/2$ must both be P. They differ by 2, a legal move, which is impossible.

For each $i\ge14$ the seven offsets $i-12,i-10,\ldots,i$ are all computed after the seed. The argument forces agreement at $i$. At $s=2$ the legal seeds $(0,0)$ and $(0,1)$ give respectively $(2,2,0)$ and $(1,2,0)$ at offsets 13 through 15, proving sharpness.

## Verification

Run from the repository root with Lean 4.36.0 and Python 3.9+.

```sh
lean +leanprover/lean4:v4.36.0 scripts/imark_26_27/TwoStones.lean
python scripts/imark_26_27/check_two.py
```

The shared file proves `mex_spec`, uniform convergence (`upper14` and `correct`) and the legal sharpness witness (`lower14`). Python independently propagates sets of possible values for all legal seeds at starts 0 through 1,000,000 and compares the bounded-lookback evaluator with direct recursion through 10,000.

A search on 2026-12-29 found no prior proof of this table entry. The argument awaits independent review.
