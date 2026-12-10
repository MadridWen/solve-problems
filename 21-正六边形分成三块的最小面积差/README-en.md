# Minimum area gap in a three-piece lattice hexagon partition

[中文证明](README.md)

Partition a regular triangular-grid hexagon of side $n$ along grid lines into three pairwise noncongruent convex polyiamonds. In units of elementary triangles, let $D_3(n)$ be the minimum of the largest area minus the smallest. For example, a hexagon of side 11 admits areas $240,243,243$. The two pentagons of area 243 have different shapes.

**Result.** We give a proof of Conjecture 6.3 of Érika Roldán for all $n\ge2$. We use the structural classification and T-cut optimization from the source. The additional steps exclude all but two chord lengths and establish attainment under the noncongruence condition. The source gives finite computations and several exact infinite families. This AI-assisted proof draft awaits independent human review. The Lean verification scope for the integer optimization and coordinate geometry is given below. [Roldán, arXiv:2612.12915v1, §§4–6](https://arxiv.org/html/2612.12915v1)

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

## Lean verification scope

[HexagonBridge.lean](HexagonBridge.lean) treats every $n\ge2$. Its integer `d` denotes twice the area gap. The formalization computes $a=\lfloor\sqrt{3n^2}\rfloor$ and proves the enclosing square bounds.

| Theorem | Scope |
| --- | --- |
| `HexagonBridge.realized_formula` | Three concrete, pairwise noncongruent convex grid polygons attain the formula, including the boundary cases $n=2,3$. No classification hypothesis. |
| `HexagonBridge.small_gap_partition` | For each $n\ge2$ an admissible partition has gap at most $2a+1$. No classification hypothesis. |
| `HexagonBridge.minimum` | Assuming the source classification and its geometric case bounds, every admissible partition has gap at least the proposed value. Together with attainment this gives the exact minimum. |

[HexagonModel.lean](HexagonModel.lean) defines `Feasible` directly from three polygons. Each piece is the intersection of three closed axial strips, with every corner listed once and successive corners on a common supporting line. The polygons must cover every elementary triangle of the hexagon exactly once and no others. Their areas come from the shoelace sums of their vertices. The theorem `cell_iff_vertices` proves that, for these integral strips, testing the centroid of a unit triangle is equivalent to testing all three of its vertices.

[HexagonCongruence.lean](HexagonCongruence.lean) compares complete undirected edge multisets under translations, 60-degree rotations and reflections. The correspondence with the usual Euclidean formulation uses two elementary geometric facts. A convex triangular-grid polygon is the intersection of its supporting strips in the three grid directions. An isometry taking one grid edge to another permutes the six unit directions, and matching one vertex fixes a lattice translation. This identification of the Euclidean objects with the coordinate model is explained on paper.

The [T-cut witnesses](HexagonBridgeT.lean) and [parallel-chord witness](HexagonBridgeParallel.lean) verify ordered corners, exact coverage of unit triangles, pairwise noncongruence and shoelace area within this model. The underlying integer optimization and coordinate identities are in [Hexagon.lean](Hexagon.lean), [HexagonGeometry.lean](HexagonGeometry.lean) and [HexagonParallel.lean](HexagonParallel.lean).

One premise in `minimum` remains external to Lean: `∀ d, Feasible n d → CutCase n d`. It packages the source's Theorem 1 classification, the Y and large-cap bounds, the small-cap deviation bound, the lower bound for a fixed T-cut length, and the area and distinct-length conditions for two full chords. The paper proof above cites these results. The coordinate constructions discharge all candidate-attainment requirements. The final optimality and unconditional witness theorems' `#print axioms` output lists only Lean's core `propext`, `Classical.choice` and `Quot.sound`.

Run from this directory with Lean 4.19.0:

```sh
obj_dir="$(mktemp -d)"
export LEAN_PATH="$obj_dir"
for module in HexagonGeometry Hexagon HexagonParallel HexagonCongruence HexagonModel HexagonBridgeT HexagonBridgeParallel HexagonBridge; do
  lean -DwarningAsError=true -o "$obj_dir/$module.olean" "$module.lean" || exit 1
done
```

From the repository root, run `python3 scripts/lean_19_23/check.py` to rebuild the full batch in dependency order, replay its declarations and audit theorem dependencies. [Verification script](../scripts/lean_19_23/check.py)
