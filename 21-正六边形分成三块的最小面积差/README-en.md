# Minimum area gap in a three-piece lattice hexagon partition

[中文证明](README.md)

Partition a regular triangular-grid hexagon of side $n$ along grid lines into three pairwise noncongruent convex polyiamonds. In units of elementary triangles, let $D_3(n)$ be the minimum of the largest area minus the smallest. For example, a hexagon of side 11 admits areas $240,243,243$. The two pentagons of area 243 have different shapes.

**Result.** We give a proof of Conjecture 6.3 of Érika Roldán for all $n\ge2$. We use the structural classification and T-cut optimization from the source. The additional steps exclude all but two chord lengths and establish attainment under the noncongruence condition. The source gives finite computations and several exact infinite families. This AI-assisted proof draft has not undergone independent human review or Lean verification. [Roldán, arXiv:2612.12915v1, §§4–6](https://arxiv.org/html/2612.12915v1)

![A side-11 hexagon cut into a trapezoid of area 240 and two noncongruent pentagons of area 243](hexagon-11.svg)

## Statement

Write $r=\sqrt3\,n$, $a=\lfloor r\rfloor$, $b=a+1$. For an integer $n<x<2n$ put

$$
e=x^2-3n^2,\qquad \gamma=3n-x,\qquad \rho=\min_{j\in\mathbb Z}|x-n-4j|,
\qquad T(x)=\max\left(\gamma\rho,\frac{3|e|+\gamma\rho}{2}\right).
$$

Let $P(a,b)$ be the range of the three integers $a^2-n^2$, $b^2-n^2$, $8n^2-a^2-b^2$. Then

$$D_3(n)=\min\{T(a),T(b),P(a,b)\}.$$

When $n=2,3$, omit the terms containing $b=2n$. The quantities $T,P$ are Roldán's $\mathrm{II},\mathrm{I}$.

## Proof

Theorem 1 of the source classifies every partition as a two-cut partition starting with a chord of the original hexagon, or a partition with a Y-junction. By Lemma 4.5 and Proposition 4.6 no admissible Y-partition exists at $n=2$, and its gap is at least $12n-5$ for $n\ge3$. Call a piece separated from the hexagon by a single full chord a cap. A cap consisting of $m<n$ strips is a trapezoid whose chord length is $x=n+m$. Its deviation from the mean area $2n^2$ is $e=x^2-3n^2$. For a cap with at least $n$ strips the deviation is at least $n^2$ (Proposition 5.1). Any one deviation of magnitude $M$ forces the overall gap to be at least $3M/2$, since the three signed deviations sum to zero.

**Attainment of both candidate T-cuts.** Assume $n\ge4$ and let $x$ be either $a$ or $b$. Then $2\le m=x-n\le n-1$. Use axial coordinates $(u,v)$ with $|u|,|v|,|u+v|\le n$. Set $\alpha=n-m$, remove the cap $v\ge\alpha$, and divide the remainder at $u=w$, where $w$ is the nearest integer to $m/4$, rounding ties upward. In particular $1\le w<m$ and $|m-4w|=\rho$. Lemma 6.4 and its proof give exactly the unconstrained minimum $T(x)$ for this choice.

The remaining two pieces have vertices, in cyclic order,

- $(w,-n),(n,-n),(n,0),(m,\alpha),(w,\alpha)$,
- $(w,\alpha),(w,-n),(0,-n),(-n,0),(-n,\alpha)$.

Their edge lengths are $n-w,n,\alpha,m-w,n+\alpha$ and $n+\alpha,w,n,\alpha,n+w$, respectively. All edges have positive length. One pentagon has exactly one edge longer than $n$ and the other has two. They are noncongruent and both differ from the trapezoidal cap. Thus both candidate T-cut values are attained by admissible partitions. The two-parallel-chord construction in Proposition 5.3 attains $P(a,b)$ with two different trapezoids and a hexagon.

**A uniform upper bound.** Put $A=3n^2-a^2$, $C=b^2-3n^2$, so $L=A+C=2a+1$. We prove $D_3(n)\le L$, observed numerically in §5 of the source. The deviations in the parallel-chord construction are $-A,C,A-C$. If $L/3\le A\le2L/3$, the third lies between the first two and $P(a,b)=L$. Otherwise $\min(A,C)<L/3$. For the corresponding $x=a$ or $b$ we have $3|e|<L$. Also $a\ge3n/2$: for even $n$ this follows from $r>3n/2$, and for odd $n$ from $(\sqrt3-3/2)n>1/2$. Thus $\gamma\rho\le2(3n-a)\le2a<L$. Both arguments of the maximum defining $T(x)$ are below $L$. In either case an admissible partition gives the desired bound.

**Excluding every other length.** Set $B=\tfrac32(1+\sqrt3)n$. As $n\ge4$,
$$
D_3(n)\le 2a+1<2\sqrt3\,n+1<B
$$
by $(3-\sqrt3)n/2>1$. Both $12n-5$ and $3n^2/2$ exceed $B$. Hence no optimum can be a Y-partition or have a cap with at least $n$ strips. For any other cap with length $y\notin\{a,b\}$, the inequalities $|y-r|>1$ and $y>n$ imply

$$|y^2-r^2|=|y-r|(y+r)>(1+\sqrt3)n.$$

Its gap would exceed $B$ as well. Thus every cap of an optimal partition has length $a$ or $b$.

If the second cut ends on the first one, Lemma 6.4 bounds the gap below by the corresponding $T$. If both cuts are full, the two outer caps must have different lengths, because equal strip counts give congruent caps. They therefore have lengths $a,b$ and the third area is fixed by subtraction, giving gap $P(a,b)$. Each candidate is attainable, which proves the formula for $n\ge4$.

**Boundary cases.** For $n=2$, the only cap of fewer than two strips has $x=3$. Two such full cuts would give congruent caps. A cap of at least two strips forces a gap of at least 6. A T-cut with $x=3,w=0$ yields the distinct areas $5,8,11$ and realizes the minimum $T(3)=6$ from Lemma 6.4. For $n=3$, the alternative short cap $x=4$ has deviation $-11$ and every cap of at least three strips has deviation at least 9. Both force gaps above 8. Two equal full chords of length 5 give congruent caps. A T-cut with $x=5,w=1$ yields areas $15,16,23$ and realizes $T(5)=8$. ∎

## Exact cross-check

Run `python3 verify.py`. It exhausts all first chords and all second cuts of the remaining polygon for $2\le n\le16$. It computes areas by the shoelace formula, comparing equal-area pieces up to translations and the twelve triangular-grid symmetries. A separate integer routine evaluates the conjectured expression. The Y-junction exclusion uses the published lower bound. The resulting gaps, in order, are

```text
6, 8, 5, 9, 12, 9, 20, 25, 23, 3, 21, 43, 36, 19, 24
```

Use `python3 verify.py --max-n 30` for a longer check.
