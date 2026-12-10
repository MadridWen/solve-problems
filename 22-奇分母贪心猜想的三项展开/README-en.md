# Three-term odd greedy Egyptian fractions

[中文证明](README.md)

The odd greedy algorithm repeatedly subtracts the largest reciprocal of a positive odd integer that does not exceed the current remainder. Does it terminate for every reduced positive rational with odd denominator? We follow Louwsma and Martino in allowing repeated denominators. For inputs below $2/3$, the conventions allowing and forbidding repetition coincide. Their published paper classifies two-term expansions and records the general termination question as open. [Louwsma and Martino, *Integers* 25 (2025)](https://math.colgate.edu/~integers/z46/z46.pdf)

We give a criterion for **exactly three steps** at any fixed odd numerator $a\ge3$ and compute the relative natural density of the denominators it selects. We also give a period for the stopping decision at any fixed finite time. General termination remains open. This AI-assisted proof has not received independent human review.

## Three steps

Fix odd $a\ge3$ and odd $b>a$ coprime to $a$. Let $x$ be the first greedy denominator and put $r=ax-b$. The defining inequality $x-2<b/a\le x$ is equivalent to $0\le r<2a$ with $x$ odd. Reduction of the input gives $r\ne0$, so $r$ is even, $2\le r<2a$, and $\gcd(a,r)=1$. The remainder is $r/B$, where $B=bx=ax^2-rx$ is odd. Unreduced intermediate fractions give the same greedy choices.

If the second denominator is $y$, the same argument gives $s=ry-B$ odd with $1\le s<2r$. The remaining fraction is $s/(By)$. Its numerator and denominator are odd, so exactly one more step is needed precisely when $s\mid By$.

**Criterion.** For each allowed $r,s$, factor $s/\gcd(s,r)=\prod_p p^{e_p}$ and set $h=\prod_p p^{\lceil e_p/2\rceil}$. Enumerate positive odd $x$ satisfying

$$
ax^2-rx+s\equiv rh\pmod{2rh}.
$$

The resulting $b=ax-r>a$ are exactly the desired denominators, each counted once.

**Proof.** Since $B=ry-s$, divisibility of $By$ by $s$ amounts to $s\mid ry^2$, or equivalently $h\mid y$. As $h$ is odd, $(B+s)/r$ is an odd multiple of $h$ exactly when $B+s\equiv rh\pmod{2rh}$. Conversely, the congruence and $b>a$ give such a positive $y$. The bounds on $r$ and $s$ ensure $x$ and $y$ are the greedy denominators. Uniqueness at both steps makes the branches disjoint. ∎

Every odd $a\ge3$ realizes three steps at infinitely many denominators. Take $r=2$ and positive odd multiples $x$ of 3 large enough that $b=ax-2>a$. Then $\gcd(a,b)=1$ and $B\equiv a-2\pmod4$, so $s\equiv -a\pmod4$. Thus either $s=1$, or $s=3$ and $3\mid B$. Both give $s\mid By$. Three is the smallest possible length under these hypotheses because $r,s$ are strictly positive.

## Exact densities

Let $R_{a,r,s}$ count the odd roots of the displayed congruence modulo $m=2rh$. Each root contributes one progression for $b$ modulo $am$. Positive odd denominators coprime to $a$ have density $\varphi(a)/(2a)$ in the positive integers. The relative density for three terms therefore equals

$$
\delta_3(a)=\frac{2}{\varphi(a)}\sum_{r,s}\frac{R_{a,r,s}}{2rh},
$$

with $r,s$ in the ranges above. At $a=3,5,7,9$ it equals $7/10$, $527/924$, $27539/39780$, and $13637273/56328426$, respectively.

For instance, at $a=3,r=2$ one has $B\equiv1\pmod4$, $s=1$, and every odd $x$ works. This gives $b\equiv1\pmod6$. At $r=4$ one has $B\equiv7\pmod8$, forcing $s=5$. The condition $5\mid4y^2$ reduces to $5\mid B=x(3x-4)$, giving $x\equiv0,3\pmod5$. Together the successful residues for $b$ modulo 30 are $1,5,7,11,13,19,25$ out of ten admissible residues.

## A period for any fixed step bound

For a positive numerator $u$ and $k\ge0$, set

$$
M(u,0)=2,\quad
M(u,k)=u\,\operatorname{lcm}(2,M(1,k-1),\ldots,M(2u-1,k-1))\quad(k\ge1).
$$

Two positive odd denominators congruent modulo $M(u,k)$ have the same stopping behavior for their first $k$ steps. They either stop at the same step or both survive. The fractions can be unreduced.

Induct on $k$. At $k=0$ the assertion is vacuous. At a positive depth, $M(u,k)$ is divisible by $2u$, so the unreduced next numerator $r=(u-b)\bmod 2u$ agrees for both denominators. When $r=0$ they both stop. Otherwise $uM(r,k-1)$ divides their difference, so both $b$ and $x=(b+r)/u$ agree modulo $M(r,k-1)$ across the two runs. The new denominators $bx$ therefore agree modulo the modulus for the induction hypothesis. ∎

There is no uniform bound on the length even at a fixed numerator $u>1$. Pihko constructs terminating reduced-numerator trajectories $u,u+1,\ldots,p-1,1$ for every odd prime $p>u$. Earlier work also tracks greedy trajectories by modular computations. We make no priority claim for the methods used here. [Pihko (2010), Corollary 3.6](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf) · [Eppstein's correspondence](https://ics.uci.edu/~eppstein/numth/egypt/3-179.html) · [Louwsma and Martino's preprint](https://arxiv.org/abs/2309.07280) · [Recent modular implementation](https://gist.github.com/3blanketdog/de0f04e8fb7a5ce4d8e7a8ad4a82cd67)

Run `python3 verify.py` to enumerate the roots, compute exact densities, and independently compare the criterion with direct rational greedy subtraction for all 121,629 reduced fractions with odd $3\le a\le31$ and odd $a<b\le20001$. [Verification code](verify.py)

## Lean verification

Run `lean -DwarningAsError=true OddGreedy.lean` in this directory with Lean 4.19.0. The file uses the bundled Std library. It defines the actual odd denominator selection, the unreduced remainder, and a bounded run returning its exact stopping step. [Lean source](OddGreedy.lean)

| Theorem | Scope |
| --- | --- |
| `firstDen_spec`, `step_identity` | The selected positive odd denominator $x$ is the least one with $b\le ux$. The identity $ux=b+r$ clears denominators in the subtraction giving $r/(bx)$. |
| `reduced_three_steps` | For every odd $a>1$ coprime to odd $b$, the first two remainders are positive. With $r,y,s$ computed by the algorithm, the run stops at step three exactly when $s\mid ry^2$. |
| `squareGenerator_spec`, `reduced_quadratic_test` | For every $r,s$, Lean constructs $h$ satisfying $s\mid rt^2\iff h\mid t$. For every odd $a>1$ coprime to odd $b$, the resulting quadratic congruence is equivalent to the actual run stopping at step three. |
| `numerator_three_mod_thirty`, `numerator_three_class_counts` | For all positive odd $b$ coprime to 3, the run on $3/b$ stops in exactly three steps precisely in the seven stated residue classes modulo 30. Lean also checks the counts 7 and 10 in one full period, giving relative density $7/10$. |
| `period_pos`, `fixed_horizon_period` | The stated $M(u,k)$ is positive at every positive numerator and every depth. Congruent starting denominators give equal bounded runs, including the exact stopping step when one exists. |

The proof above computes $h$ by prime factorization. Lean uses an equivalent finite procedure. For $s>0$, start at $s$ and take the gcd with each $1\le t\le s$ for which $s\mid rt^2$. The identity $\gcd(rx^2,ry^2)=r\gcd(x,y)^2$ makes the gcd of two solutions another solution. For any larger solution $t$, the tested range contains the solution $\gcd(s,t)$. Consequently the computed positive $h$ divides every solution and is itself a solution. This property uniquely determines the integer obtained by either method.

The density argument and numerical table are covered by the written proof and Python calculation. The Lean file prints the axioms of its main theorems. The run reported only `propext`, `Classical.choice`, and `Quot.sound`.

[OddDensity.lean](OddDensity.lean) proves the limit for numerator 3. Let $E(N)$ count eligible denominators in $4\le b<4+N$, and $S(N)$ count runs terminating at exactly three terms. For every positive $m$ and every $N\ge30m$, `relative_density` proves $E(N)>0$ and $|S(N)/E(N)-7/10|<1/m$, using the equivalent inequality after clearing denominators.

From the repository root, run `python3 scripts/lean_19_23/check.py` to rebuild the full batch in dependency order, replay its declarations and audit theorem dependencies. [Verification script](../scripts/lean_19_23/check.py)
