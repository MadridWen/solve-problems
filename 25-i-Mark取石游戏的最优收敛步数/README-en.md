# 25 · Sharp convergence for restricted seeds in i-Mark

[中文证明](README.md) · [Python checks](verify.py) · [Lean arithmetic proof](RestrictedMark.lean)

From a heap of size $n$, subtract 1 or 3 without going below zero, or divide a positive heap exactly by 2 or 3. The player unable to move loses. The Grundy value $G(n)$ is the least nonnegative integer missing from the values of the legal followers. In particular $G(0)=0$.

Nivasch and Rubinstein, [A convergence technique for the game i-Mark](https://arxiv.org/abs/2503.23196), §2, define a guess sequence $H$. Start at $6k$ with three guesses, then compute mex using $H$ for subtraction and **true** $G$ for division, even within the guessed interval. Lemma 11 rules out unrestricted convergence. In §6 the authors observe experimentally that seeds $(a,0,b)$ with $a,b$ nonzero seem to converge within 26 steps. The follower bounds give $1\le a\le4$, $1\le b\le3$, $k\ge1$. At zero a nonzero first guess is inadmissible.

**Claim.** The sharp uniform bound is **23**. Agreement at offsets 23, 24 and 25 forces agreement forever. Here is a witness at $k=23897$, starting at 143382.

| Seed | Offset 22 | 23 | 24 | 25 |
| --- | ---: | ---: | ---: | ---: |
| $(1,0,1)$ | 3 | 0 | 1 | 0 |
| $(2,0,2)$ | 2 | 0 | 1 | 0 |

## Tracking disagreement

Write $M(a,b,\ldots)=\operatorname{mex}\{0,a,b,\ldots\}$. Each block starting at $6j$, $j\ge k$, takes the form $(A_j,0,B_j,X_j,Y_j,0)$ with $A_j,B_j,Y_j$ positive. Indeed the first three entries have the required form initially. The fourth offset has a move to zero, and the fifth has only positive followers. The next block therefore starts with a positive entry, then a zero (both followers positive), then a positive entry. The true sequence begins $0,1,0,2,3,1,3,0,2$, so the same induction applies from 6 and the true seed is always included. The rules give

$$
\begin{aligned}
X_j &= \operatorname{mex}\{A_j,B_j,G(2j+1)\},\\
Y_j &= M(X_j,G(3j+2)),\\
A_{j+1} &= M(X_j,G(3j+3),G(2j+2)),\\
B_{j+1} &= M(G(3j+4)).
\end{aligned}
$$

Thus $G(6j+3)=0$ iff $G(2j+1)\ne0$ for $j\ge1$. Agreement at any $X_j$ settles everything thereafter.

Suppose two runs disagree on the triple at 23. Only its middle entry $A_{k+4}$ can differ. Hence they differ at each of $X_k,\ldots,X_{k+3}$, forcing

$$
G(2k+1)=G(2k+3)=G(2k+5)=G(2k+7)=0. \tag{1}
$$

For $k+1\le u\le k+3$ put $C=G(3u),D=G(2u),E=G(3u+1)$. Then $B_u=M(E)$, $A_u=M(X_{u-1},C,D)$ and $X_u=M(A_u,B_u)$.

1. If $E\ne1$, then $B_u=1$. Different $X_u$ require one $A_u=2$, so neither $C$ nor $D$ equals 2.
2. If $E=1$, then $B_u=2$. One $A_u$ must equal 1, so neither $C$ nor $D$ equals 1.
3. If $E\ne1$ and $G(3u+3)=0$, then $G(2u+2)=1$. Indeed the two $X_u$ are 2 and 3. Otherwise both next $A_{u+1}$ would be 1, contradicting the required disagreement.

## Excluding the four zeros with these three conditions

Take $k\ge10$. None of the four odd indices in (1) can be 3 or 6 modulo 9. Its quotient by 3 would be at least 7 and congruent to 1 or 5 modulo 6, with value zero. The original value would then be positive. The only possible strings of residues modulo 9 are $(5,7,0,2)$ and $(7,0,2,4)$. Thus $m=2k+3$ or $2k+5$ satisfies $m\equiv9\pmod{18}$.

In what follows, for $n\ge8$ congruent to 2 modulo 6 we use $G(n)=M(G(n/2))$. For $n\ge10$ congruent to 4 modulo 6 we use $G(n)=M(G(n-1),G(n/2))$.

**Case 1.** Write $m=2r+1$ with $r$ congruent to 4 or 22 modulo 36. Both $r,r+1$ lie in the range of the three conditions. Since $G(3r+1)=0$, neither $G(3r)$ nor $G(2r)$ is 2. Hence $G(r)\ne1$.

Now $G(r+1)=G(m)=0$ gives $G(2r+2)=1$. Conditions 2 and 1 at $r+1$ force $G(3r+4)\ne1$ and $G(3r+3)\ne2$. But $G(3r+3)=M(G(3r),G(3r+2))$. If $G(3r+2)=1$, this mex is 2. Consequently $G(3r+2)\ne1$, giving $G(3r/2+1)=1$. For $r\equiv4\pmod{36}$ this index is 1 modulo 6, impossible.

For $r\equiv22\pmod{36}$, we have $G(r/2)=0$. Thus $G(r)\ne1$ forces $G(r-1)=1$, so $G(3r-3)=0$. Adjacent values differ, so $G(3r/2)\ne1$. It follows that

$$
G(3r)=M(G(3r-3),G(3r/2),G(r))=1.
$$

Hence $G(3r+3)\ne1$. Since $G(3r/2+2)=0$, this gives $G(3r+4)=1$, a contradiction.

**Case 2.** Write $m=2r-1$ with $r$ congruent to 14 or 32 modulo 36. At $u=r$ we have $G(3r+1)=0$, so $G(2r)\ne2$. As $G(m)=0$, we get $G(2r)=M(G(r))$, hence $G(r)\ne1$ and $G(r/2)=1$. For $r\equiv14\pmod{36}$ this index is 1 modulo 6, impossible.

For $r\equiv32\pmod{36}$ put $w=(2r+2)/3\equiv22\pmod{24}$. Then $G(w/2)=0$, so $G(r+1)\ne0$ and $G(3r+3)=0$. Condition 3 gives

$$
1=G(2r+2)=M(G(m),G(r+1),G(w)).
$$

Thus neither $G(r+1)$ nor $G(w)$ equals 1. Since $G(r+1)=M(G(r),G(r-2))$ and $G(r)\ne1$, we have $G(r-2)=1$. Similarly $G(w)=M(G(w-1),G(w/2))$ forces $G(w-1)=1$. Division by 3 takes $r-2$ to $(w-2)/2$, whose value must therefore differ from 1. This gives $G(w-2)=1$, contradicting $G(w-1)=1$.

These cases cover all four residues of $m$ modulo 72. For $k=1,\ldots,9$, direct enumeration of all twelve seeds gives first agreement offsets $3,3,7,11,13,7,13,7,7$. This completes the upper bound. The opening example gives sharpness.

## Algorithm and verification

Precompute through 28. For $n\ge29$ start at $6\lfloor(n-23)/6\rfloor$ with $(1,0,1)$ and stop at $n$. Recurse with memoization for the division options. Each subquery first shifts by at most 28 and then divides by at least 2. After $a$ halvings and $b$ divisions by 3, the argument is within $28\sum_{i\ge1}2^{-i}=28$ of $n/(2^a3^b)$. This gives $O((\log n)^2)$ distinct states. This counts states only and leaves the bit cost of arithmetic separate.

Run in this directory with Python 3.9+ and Lean 4.36.0.

```sh
python verify.py
lean +leanprover/lean4:v4.36.0 RestrictedMark.lean
```

Python checks the local implications, all twelve seeds for $1\le k\le23897$, the sharpness witness and the fast algorithm against direct computation through 143410. The Lean theorem `no_obstruction` excludes the arithmetic obstruction for all $k\ge10$ assuming the local rules and the necessary conditions above. Their derivation from the game is on paper. The finite checks and the algorithm are outside the formalization.

No earlier resolution of this restricted-seed observation was found in the search on 2026-12-29. The argument awaits independent review.
