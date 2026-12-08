# 第 18 题《平方自由数与二的幂》续研

沿用仓库的版本，给定奇数 $n>1$，寻找正整数指数 $e$，使 $2^e<n$ 且 $n-2^e$ 平方自由。这里得到的是有限素数集合的避开定理、显式指数上界，以及把避开结果转成正平方自由分解的充分条件。Erdős 第 11 题仍开放。Hercher 已将所有奇数的有限核验推进到 $2^{50}$。

[原提交](https://github.com/MadridWen/solve-problems/commit/db2affe844d623a8750263b983949a4f060203f8) · [Erdős 第 11 题](https://www.erdosproblems.com/11) · [Hercher 论文](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.html)

## 1. 乘法阶与中国剩余定理

设 $p$ 为奇素数，$m_p=\operatorname{ord}_{p}(2)$，$d_p=\operatorname{ord}_{p^2}(2)$。Lean 证明了完整的升阶公式

$$
d_p=\begin{cases}
m_p,&2^{p-1}\equiv 1\pmod{p^2},\\
p m_p,&2^{p-1}\not\equiv 1\pmod{p^2}.
\end{cases}
$$

由欧拉定理，$d_p\mid p(p-1)$。非 Wieferich 情形下 $d_p\nmid p-1$，所以 $p\mid d_p$。为证明完整公式，模 $p$ 约化给出 $m_p\mid d_p$。在模 $p^2$ 的环中写 $2^{m_p}=1+x$，其中 $x$ 是 $p$ 的倍数，因此 $x^2=px=0$，所以 $(1+x)^p=1$。由此 $d_p\mid pm_p$。结合 $m_p\mid p-1$，得到上面的两种情况。

对给定目标 $a$，若 $2^e\equiv a\pmod{p^2}$ 有解，那么所有这样的 $e$ 恰好组成模 $d_p$ 的一个同余类。将它投影到任意 $q\mid d_p$，至多禁掉模 $q$ 的一个余数。更一般地，模 $q$ 的禁余数集合只要大小小于 $q$，就一定能选到一个允许余数。两两互素的模数可以用 CRT 合并。若模数积为 $Q$，则 CRT 类总有一个代表落在 $1\le e\le Q$。

对待避开的有限奇素数集合 $P$，假设其中所有 Wieferich 素数都属于 $\{1093,3511\}$。对这两个素数和普通素数 13，复用原文件的 $d_{13}=156$、$d_{1093}=364$、$d_{3511}=1755$。它们的阶均被 13 整除，合起来在模 13 下至多禁掉三个余数，且可以选一个正余数。其余素数各自用模 $p$ 的约束。令

$$
Q=\prod_{q\in\{13\}\cup(P\setminus\{1093,3511\})}q.
$$

于是存在 $1\le e<Q$，整个模 $Q$ 的指数类都避开这些平方。即使 $P$ 不含 13，公式也允许额外加入 13。只有普通素数时，可以直接用这些素数作 CRT 模数，得到 $e\le\prod_{p\in P}p$。

## 2. 用完整的阶缩短指数

单个坏指数类在 $1,\ldots,H$ 中至多占据 $\lceil H/d_p\rceil=1+\lfloor(H-1)/d_p\rfloor$ 个位置。若

$$
\sum_{p\in P}\left\lceil\frac{H}{d_p}\right\rceil < H,
$$

这段区间里就有避开所有 $p^2$ 的指数。Lean 将两个坏指数减一后按 $d_p$ 整除取商。同一坏类里的位置如果商也相同，余数与商就唯一确定同一个位置。因此一类能覆盖的位置数至多等于可用商的数量，再用各坏类位置数之和估计并集大小。

### 一个按素数个数计的线性上界

令 $k=|P|$。如果 $P$ 中所有 Wieferich 素数都属于 $\{1093,3511\}$，则

$$
\sum_{p\in P}\frac1{d_p}<\frac13,
\qquad
1\le e\le\max\!\left(1,\left\lceil\frac{3k}{2}\right\rceil\right).
$$

第二个结论由上面的区间计数推出。$k>0$ 时取 $H=\lceil 3k/2\rceil$，则坏位置总数至多 $k+H\sum_{p\in P}1/d_p<H$。第一步的倒数和上界用以下计算与纸笔论证。

1. 对所有 $3\le p\le2^{14}$ 的奇素数，用 $p(p-1)$ 作阶的初始倍数。逐个尝试除去质因数，最后检查所得数确实回到 1，且继续除去任何一个质因数都无法回到 1。令 $B=10^9$，程序精确算得 $\sum\lceil B/d_p\rceil=320609469$。
2. 考虑 $j\ge14$ 和区间 $(2^j,2^{j+1}]$。其中属于 $P$ 的素数均为非 Wieferich，故 $d_p=p m_p$。设 $T=2^{\lfloor j/2\rfloor}$。固定 $m_p=r\le T$ 时，这些素数都整除 $2^r-1$。每个素数大于 $2^j$，所以数量至多 $r/j$，贡献至多 $1/(j2^j)$。对 $r\le T$ 求和得到 $T/(j2^j)$。
3. 区间内所有素数都整除 $\binom{2^{j+1}}{2^j}$，因为它们在分子阶乘中出现而在分母阶乘中不出现。由 $\binom{2^{j+1}}{2^j}<2^{2^{j+1}}$，区间素数总数至多 $2^{j+1}/j$。因此 $m_p>T$ 的贡献至多 $2/(jT)$。
4. 合计每个区间至多 $3/(j2^{\lfloor j/2\rfloor})$。从 $j=14$ 起求和，至多 $(3/14)\cdot(4/128)=3/448$。于是 $320609469/10^9+3/448=2291141283/7000000000<1/3$。

Lean 验证了从倒数和假设推出线性指数界的步骤。小素数倒数和由 Python 整数运算核验，二进分段尾界采用上面的书面证明。此论证对任何符合假设的有限集合 $P$ 成立。把它用于某个范围内的全部奇素数，需要该范围内的 Wieferich 信息。PrimeGrid 公布的搜索覆盖 $2^{64}$ 以下，实验脚本独立复核到 $2^{14}$。

[Granville–Soundararajan 关于平方自由数和 Wieferich 素数的工作](https://dms.umontreal.ca/~andrew/PDF/wieferich.pdf) · [PrimeGrid 搜索结果](https://www.primegrid.com/forum_thread.php?id=10037&nowrap=true#158973)

## 3. 七个素数的最优上界是 9

| $p$ | 3 | 5 | 7 | 11 | 13 | 1093 | 3511 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $d_p$ | 6 | 20 | 21 | 110 | 156 | 364 | 1755 |

对于 $H=9$，模 6 的坏类最多挡两个位置，其余六类各挡至多一个。Lean 证明了 $e\le9$ 对每个目标都成立。反向的最优性也通过了 Lean 核验。取 $n=6020639494541694981029$，指数 1 到 8 分别被 $3,5,7,11,13,1093,3,3511$ 的平方挡住。这个 $n$ 由模 2 及各素数平方的 CRT 构造，模 $9$ 的阶为 6，所以 3 的平方同时挡住指数 1 和 7。

对同一个 $n$，脚本逐模数选最小正安全余数的 CRT 实现返回了 $e=5006$，已经使 $2^e>n$。短区间给出的第一个安全指数是 9，且这里确实有

$$
n-2^9=3\cdot7\cdot83\cdot787043\cdot4388809955833.
$$

脚本用试除核验了五个因子都是素数，故这个例子最小的有效指数就是 9。

| 待避开的奇素数 | 个数 | 投影 CRT 模数积的位数 | 首个通过区间计数的 $H$ | 线性上界 |
| --- | ---: | ---: | ---: | ---: |
| 上述七个 | 7 | 5 | 9 | 11 |
| $p\le100$ | 24 | 37 | 32 | 36 |
| $p\le1000$ | 167 | 415 | 233 | 251 |
| $p\le10000$ | 1228 | 4291 | 1776 | 1842 |

## 4. 怎样满足 $2^e<n$

对单个奇数 $n$，令 $H=\lfloor\log_2(n-1)\rfloor$。此时 $1,\ldots,H$ 恰好是允许的正指数。只要待检集合包含所有满足 $p^2\le n-2$ 的奇素数，并且通过区间计数判据，就有平方自由分解。这个充分条件已用 Lean 核验。实际检测时可以跳过 $p\mid n$ 的素数，因为它们的平方无法整除任何 $n-2^e$；对选定的 $e$，平方因子的检查范围还能收紧到 $p^2\le n-2^e$。

线性界的自变量是待避开的素数个数。直接取全部 $p\le\sqrt{n-2}$ 时，这个上界一般比允许的 $\lfloor\log_2(n-1)\rfloor$ 大得多。证明原猜想仍需要在对数长度的区间内同时控制剩余的大素数平方。

可以用计数说明这个差距在**多数目标**上有多大。给定整数 $y\ge2$，令 $P_y$ 为不超过 $y$ 的奇素数，设 $L=H-\sum_{p\in P_y}\lceil H/d_p\rceil>0$。每个 $2^H<n\le X$ 的奇数至少有 $L$ 个指数避开小素数。如果这些指数全失败，每个都对应一个 $y<p\le\sqrt X$ 的坏平方。固定 $e,p$ 后，坏的奇数 $n$ 在模 $2p^2$ 下组成一类，至多有 $X/(2p^2)+1$ 个。计数所有 $(n,e)$，再用 $\sum_{m>y}1/m^2\le1/y$，得到例外数至多

$$
\frac{H}{L}\left(\frac{X}{2y}+\sqrt X\right).
$$

例如取 $H=\lfloor\tfrac12\log_2 X\rfloor$、$y=\lfloor H/6\rfloor\ge2$，在上述 Wieferich 条件对 $P_y$ 成立时，有 $L>H/2$。于是 $2^H<n\le X$ 中，找不到 $e\le H$ 的奇数至多 $X/y+2\sqrt X$ 个。这是关于例外数量的书面界，原猜想要求逐个排除例外。

## 5. 复核结果

Python 对 $3\le n\le10^7$ 的 4,999,999 个奇数按最小正指数逐一筛查。最小指数的最大值是 6，首次在 $n=434977$ 达到。各指数 1 至 6 的出现次数依次为 4,052,875、826,483、109,954、9,974、678、35。这是独立的小规模实验。Hercher 的已发表核验范围见前文。

| Lean 定理 | 核验内容 |
| --- | --- |
| `powerResidue_eq_iff`、`orderTwo_primeSquare`、`prime_dvd_orderTwo_square` | 幂碰撞等价于指数同余、一般奇素数的完整升阶公式 |
| `badExponents_project`、`finiteBadResidues_leaveRoom` | 坏指数投影与有限禁余数避开 |
| `boundedCRT`、`finiteAvoidanceCRT`、`safeExponentCRT` | 有界正代表、互素局部避开、包含特殊素数的安全指数类 |
| `shortIntervalAvoidance`、`linearIntervalAvoidance` | 短区间预算，以及在倒数和假设下的线性上界 |
| `sevenPrimes_shortBound`、`sevenPrimes_sharpWitness` | 七个素数的 9 上界及其最优性 |
| `squarefree_sub_of_avoid`、`squarefree_from_shortInterval` | 给定正差和所需避开条件，得到平方自由项 |

Lean 4.19.0 与 Mathlib v4.19.0 实际编译通过。新增的主要定理经 `#print axioms` 检查，公理依赖均在 `propext`、`Classical.choice`、`Quot.sound` 三项之内。原文件的 `exactPeriods` 只依赖 `propext`。新增的 `sevenPrimes_sharpWitness` 依赖 `propext` 和 `Quot.sound`。复核无 `sorryAx`，有限 Lean 核验使用 `decide +kernel`。原文件的等差数列平方自由项计数，以及本报告的倒数和尾界与例外数量界，采用书面证明。

### 复现命令

准备 Lean 4.19.0 和 Mathlib v4.19.0（提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b`）。将 `mathlib_dir` 设为该 Mathlib 工作副本的绝对路径，从第 18 题目录执行。

```bash
mathlib_dir=/absolute/path/to/mathlib
followup_dir="$PWD"
check_dir="$(mktemp -d)"
lean -t 0 -s 65536 --root="$followup_dir" \
  -o "$check_dir/PowerResidues.olean" "$followup_dir/PowerResidues.lean"
(
  cd "$mathlib_dir"
  lake exe cache get Mathlib/FieldTheory/Finite/Basic.lean \
    Mathlib/Data/Nat/ChineseRemainder.lean \
    Mathlib/Algebra/BigOperators/Group/Finset/Piecewise.lean \
    Mathlib/Data/Nat/Squarefree.lean Mathlib/Tactic/LinearCombination.lean
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"' \
    _ "$check_dir" -t 0 -s 65536 --root="$followup_dir" \
    -o "$check_dir/PowerResiduesFollowup.olean" "$followup_dir/PowerResiduesFollowup.lean"
)
python3 "$followup_dir/experiment.py"
```
