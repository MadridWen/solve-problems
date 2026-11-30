# Horner 全起点分离的上下界与有限精确值

## 1. 问题和记号

对整数 $m\ge2$、$0\le b<m$，令 $H_{b,m}$ 的状态集为 $\mathbb Z/m\mathbb Z$，输入位 $a\in\{0,1\}$ 将状态 $s$ 更新为 $bs+a\pmod m$。把长度为 $n$ 的串 $u=u_1\cdots u_n$ 写成多项式

$$
U(x)=\sum_{j=1}^n u_j x^{n-j}.
$$

从共同起点 $s$ 读完 $u$ 和 $v$ 后，两个终态的差是 $P(b)=U(b)-V(b)\pmod m$，因为共同项 $b^n s$ 抵消。于是一次计算即可判定这台机器是否从每个共同起点分离这两个串。差多项式 $P$ 的系数落在 $\{-1,0,1\}$。反之，任意次数小于 $n$ 的非零此类多项式，都可用正系数和负系数的位置分别构造一对长度 $n$ 的二进制串。

令 $D_H(n)$ 为分离长度 $n$ 的任意一对不同二进制串所需 Horner 状态数的最坏值。令 $D_\forall(n)$ 为允许任意确定性有限自动机时的对应值。由定义，

$$D_\forall(n)\le D_H(n).$$

Tran 的定理 1 和定理 2 给出了 $\Omega(\sqrt{n/\log n})$ 与 $O(\sqrt n\log n\log\log n)$，第 4 节提出缩小差距。下文分别改进两个方向。[Tran 2023](https://arxiv.org/abs/2309.02766)

## 2. 下界 $D_H(n)=\Omega(\sqrt n)$

给定状态上限 $M\ge2$，给每个串记录下列签名。对每个素数 $p\le M$，只取满足 $p^{a_p}\le M$ 的最大幂 $q_p=p^{a_p}$，记录

$$
\bigl(U(b)\bmod q_p\bigr)_{0\le b<q_p}.
$$

若两个串签名相同，则对每个整数 $b$ 都有 $P(b)\equiv0\pmod{q_p}$，因为模 $q_p$ 的结果只依赖 $b\bmod q_p$。对任意 $m\le M$，分解 $m=\prod_p p^{v_p(m)}$。每个非平凡因子都整除相应的 $q_p$，故由中国剩余定理，$P(b)\equiv0\pmod m$。反过来，若这两个串在所有至多 $M$ 状态的 Horner 自动机中终态相同，它们的签名当然相同。

签名的位数以常数倍计至多为 $\sum_{p\le M}q_p\log q_p$。当 $p>\sqrt M$ 时，$q_p=p$，这部分至多为 $\pi(M)M\log M=O(M^2)$，用到了素数定理给出的 $\pi(M)=O(M/\log M)$。当 $p\le\sqrt M$ 时，每项至多 $M\log M$，一共至多 $\sqrt M$ 项，因此该部分也为 $O(M^2)$。[素数定理](https://encyclopediaofmath.org/wiki/Distribution_of_prime_numbers)

于是签名种数至多为 $2^{C M^2}$，其中 $C$ 是绝对常数。取 $M=\lfloor c\sqrt n\rfloor$，其中 $c>0$ 小到 $Cc^2<1$。对充分大的 $n$，$2^n$ 个串中必有两个签名相同，故 $D_H(n)>M$。

## 3. 上界 $D_H(n)=O(\sqrt{n\log n})$

### 3.1 将模素数的碰撞提升为整数多项式整除

设 $P$ 有至多 $n$ 个系数位置，系数均为 $0$ 或 $\pm1$。如果 $P$ 在模素数 $p$ 的每个非零剩余类上取值都为零，将 $P$ 对 $x^{p-1}-1$ 取余。由费马小定理，余式在这 $p-1$ 个点上同样为零。其次数严格小于 $p-1$，故其每个系数都为 $p$ 的倍数。

余式系数由对应指数模 $p-1$ 的一组原系数相加得到，绝对值至多为 $\lceil n/(p-1)\rceil$。若 $n\le(p-1)^2$，则每个余式系数的绝对值至多 $p-1$，只能为零。所以 $x^{p-1}-1$ 整除 $P$，特别地 $\Phi_{p-1}(x)$ 整除 $P$。这里 $\Phi_j$ 为第 $j$ 个分圆多项式，次数为欧拉函数 $\varphi(j)$。这一步沿用 Tran 引理 3 的整数提升思路。

### 3.2 合计一段区间内分圆因子的次数

对实数 $X$ 足够大，记 $\mathcal P_X=\{p\text{ 为素数}: X/2<p\le X\}$。证明

$$
\sum_{p\in\mathcal P_X}\varphi(p-1)\gg \frac{X^2}{\log X}.
$$

先估计比值 $(p-1)/\varphi(p-1)$ 的总和。对整数 $t\ge1$，由逐素因子展开，有

$$
\frac{t}{\varphi(t)}
=\prod_{\ell\mid t,\ \ell\text{ 为素数}}\left(1+\frac{1}{\ell-1}\right)
=\sum_{d\mid t}\frac{\mu^2(d)}{\varphi(d)}.
$$

这里 $\mu$ 为莫比乌斯函数。将等式对 $p\in\mathcal P_X$ 求和，并用所有不超过 $X$ 的素数放大计数，得到

$$
\sum_{p\in\mathcal P_X}\frac{p-1}{\varphi(p-1)}
\le\sum_{d\le X}\frac{\mu^2(d)}{\varphi(d)}\,\pi(X;d,1),
$$

其中 $\pi(X;d,1)$ 统计不超过 $X$、模 $d$ 余 $1$ 的素数。对 $2\le d\le\sqrt X$，Brun–Titchmarsh 不等式给出

$$
\pi(X;d,1)\le\frac{2X}{\varphi(d)\log(X/d)}
\le\frac{4X}{\varphi(d)\log X}.
$$

$d=1$ 的项由素数定理给出 $O(X/\log X)$。小模数的其余部分合计仍为 $O(X/\log X)$，因为

$$
\sum_{d\ge1}\frac{\mu^2(d)}{\varphi(d)^2}
=\prod_{\ell\text{ 为素数}}\left(1+\frac{1}{(\ell-1)^2}\right)<\infty.
$$

对 $d>\sqrt X$，形如 $1+jd$ 的素数必须有 $j\ge1$，因此 $\pi(X;d,1)\le X/d$。另外 $\varphi(d)\ge\sqrt{d/2}$。这是因为对奇素数 $\ell$ 和 $a\ge1$，$\varphi(\ell^a)=\ell^{a-1}(\ell-1)\ge\ell^{a/2}$，对 $\ell=2$ 同样成立，只有 $2^1$ 使乘积少一个 $\sqrt2$。大模数部分至多为

$$
\sqrt2 X\sum_{d>\sqrt X}d^{-3/2}=O(X^{3/4}).
$$

因此 $\sum_{p\in\mathcal P_X}(p-1)/\varphi(p-1)=O(X/\log X)$。另一方面，素数定理给出 $|\mathcal P_X|\gg X/\log X$。令 $r_p=(p-1)/\varphi(p-1)$。由于 $p-1\ge X/3$ 对充分大的 $X$ 成立，柯西–施瓦茨不等式给出

$$
\sum_{p\in\mathcal P_X}\varphi(p-1)
\ge \frac X3\sum_{p\in\mathcal P_X}\frac{1}{r_p}
\ge \frac X3\frac{|\mathcal P_X|^2}{\sum_{p\in\mathcal P_X}r_p}
\gg \frac{X^2}{\log X}.
$$

Brun–Titchmarsh 不等式采用 Montgomery 与 Vaughan 的形式。[Montgomery 与 Vaughan 1973](https://doi.org/10.1112/S0025579300004708)

### 3.3 得到分离自动机

取 $X=K\sqrt{n\log n}$，其中 $K$ 为充分大的绝对常数。对充分大的 $n$，$\mathcal P_X$ 中每个 $p$ 都满足 $n\le(p-1)^2$。若没有至多 $X$ 状态的 Horner 自动机能够分离某一对串，那么对每个 $p\in\mathcal P_X$，$P$ 在所有模 $p$ 的剩余类上为零，故 $\Phi_{p-1}$ 整除 $P$。这些分圆多项式的指标两两不同，在 $\mathbb Q[x]$ 中两两互素，所以乘积整除 $P$。取 $K$ 足够大后，该乘积次数至少为 $n$，这与非零 $P$ 的次数至多为 $n-1$ 矛盾。

综上，存在绝对常数 $c,C>0$，使得对充分大的 $n$，

$$
c\sqrt n\le D_H(n)\le C\sqrt{n\log n}.
$$

由 $D_\forall(n)\le D_H(n)$，任意确定性有限自动机的全起点分离距离也满足 $D_\forall(n)=O(\sqrt{n\log n})$。

## 4. 有限精确值

记 $N(M)$ 为存在两个不同的等长串、且任何至多 $M$ 状态的 Horner 自动机都无法分离它们时的最短串长。给两个串同时在左端补零会保留差多项式。因此

$$D_H(n)>M\quad\Longleftrightarrow\quad n\ge N(M).$$

下表给出完整的 $2\le M\le24$。因子列中的每个 $d$ 表示下界证明用到 $x^d-1$。

| 状态上限 $M$ | 最短碰撞长度 $N(M)$ | 使用的因子指数 $d$ |
| --- | ---: | --- |
| 2 | 3 | 1 |
| 3 | 4 | 2 |
| 4 | 5 | 2 |
| 5–6 | 7 | 4 |
| 7 | 11 | 4, 6 |
| 8–10 | 12 | 4, 6 |
| 11–12 | 22 | 4, 6, 10 |
| 13–15 | 24 | 10, 12 |
| 16 | 25 | 10, 12 |
| 17–18 | 39 | 10, 12, 16 |
| 19–22 | 53 | 10, 12, 16, 18 |
| 23–24 | 85 | 10, 12, 16, 18, 22 |

### 4.1 更短的碰撞必须含有的因子

令 $k=\lfloor\log_2 M\rfloor$。若 $P$ 对全部至多 $M$ 状态的 Horner 自动机都碰撞，则 $2^k\mid P(2)$。对 $k=1$，在模 $2$ 下 $2$ 与基数 $0$ 同余，所以同样适用。设 $x^j$ 是 $P$ 中的最低非零项，它的系数为 $\pm1$，于是 $P(2)/2^j$ 为奇数。这给出 $j\ge k$，即 $P(x)=x^k Q(x)$。

下界证明只需排除长度严格小于表中候选值的碰撞。此时 $Q$ 的可用系数位置最多为 $N(M)-1-k$。在表中的每个素数 $p=d+1\le M$ 的非零剩余类上，从 $P$ 的取值可以约掉 $x^k$，所以 $Q$ 依然在这些点上为零。第 3.1 节的余式论证在 $N(M)-1-k\le(p-1)^2$ 时成立。程序逐项核对这个次数条件。

唯一超出上述通用条件的行是 $M=11,12$ 用到的 $p=5$。当 $Q$ 至多有 $18$ 个位置时，指数模 $4$ 余 $2,3$ 的两类各最多有四项。两类的系数和是 $5$ 的倍数，故为零。因为 $p=7$ 已经强制 $x^6-1$ 整除 $Q$，从而 $x^2-1$ 整除 $Q$，偶次项之和与奇次项之和也分别为零。于是模 $4$ 余 $0,1$ 的两类系数和也为零，得到 $x^4-1\mid Q$。

设 $L(x)$ 为表中所有 $x^d-1$ 的首一最小公倍式。上述推导说明任何更短的碰撞都满足 $L\mid Q$。首一性保证在整数多项式环中也能整除。

### 4.2 枚举有界系数的最短倍式

当 $M=2$，直接使用 $L(x)=x-1$。其余行的 $d$ 都为偶数，故可写成 $L(x)=A(x^2)$。若 $Q$ 被 $L$ 整除，将 $Q$ 分解为 $E(x^2)+xO(x^2)$，则 $E(y)$ 与 $O(y)$ 都被 $A(y)$ 整除。它们仍具有 $0,\pm1$ 系数，且至少一个非零。反过来，任意非零的有界系数倍式 $E(y)$ 都可给出 $Q(x)=E(x^2)$。所以最小可能的 $\deg Q$ 就是最小 $\deg E$ 的两倍。

计算中由 $y^e-1=\prod_{d\mid e}\Phi_d(y)$ 得出 $A$。它的常数项为 $\pm1$。因此如非零倍式的常数项为零，则可以去掉公因子 $y^j$ 得到次数更低的倍式，再把常数项的符号取成 $+1$。设 $\deg R=r$，要寻找 $E=A R$，只需枚举 $E$ 的前 $r+1$ 个低次系数，其中第一项固定为 $1$，其余落在 $\{-1,0,1\}$。若乘数系数为 $t_i$，枚举出的前缀系数为 $c_i$，则

$$
t_i=\frac{c_i-\sum_{0\le j<i}t_j A_{i-j}}{A_0}\qquad(0\le i\le r),
$$

其中越界的 $A$ 系数取零。这唯一确定 $R$。检查其最高次系数非零，并检查乘积剩余系数是否都落在 $\{-1,0,1\}$。从小到大尝试 $r$，即可得到最小次数。$M=2$ 用相同搜索在 $x$ 上直接处理。

例如 $M=23,24$ 时，$k=4$，$\deg A=32$，通过检查的最小 $r=8$，所以长度下界为 $4+2(32+8)+1=85$。从找到的倍式还原成两串，再对 $2\le m\le24$ 的每组基数和每个起点直接模拟，确认它们确实碰撞。其他各行同样在该行最大的 $M$ 下直接验证，所以该行其余上限都共享同一组例子。更短长度的排除只用到该行最小的 $M$，因此覆盖全行。

### 4.3 确定最坏情况状态数

一状态机器总是到达同一个终态，因此 $D_H(n)\ge2$。结合上表和 $D_H(n)>M\iff n\ge N(M)$ 即得下表。

| 串长 $n$ | $D_H(n)$ |
| --- | ---: |
| 1–2 | 2 |
| 3 | 3 |
| 4 | 4 |
| 5–6 | 5 |
| 7–10 | 7 |
| 11 | 8 |
| 12–21 | 11 |
| 22–23 | 13 |
| 24 | 16 |
| 25–38 | 17 |
| 39–52 | 19 |
| 53–84 | 23 |

运行 `python3 verify.py` 会输出每一行的最短碰撞长度和具体的两个串。核验运行共考察 5,756 个倍式系数前缀，逐字模拟比较 14,843 组（模数、基数、起点）。有限结果依赖第 4.1 节的代数归约和这一可复现搜索。

## 5. 剩余问题

对 Horner 自动机，最坏情况状态数得到 $\Omega(\sqrt n)$ 和 $O(\sqrt{n\log n})$。是否能去掉上界的 $\sqrt{\log n}$ 因子，或证明它确实有必要，仍待解决。本文关于下界和精确值的论证使用了 Horner 的特定转移结构。

## 参考资料

- Nicholas Tran. *Separating Words from Every Start State with Horner Automata*. EPTCS 386, AFL 2023, pp. 243–252. [论文](https://doi.org/10.4204/EPTCS.386.19)
- H. L. Montgomery 与 R. C. Vaughan. *The large sieve*. Mathematika 20(2), 1973, pp. 119–134. [论文](https://doi.org/10.1112/S0025579300004708)
- *Distribution of prime numbers*. Encyclopedia of Mathematics. [条目](https://encyclopediaofmath.org/wiki/Distribution_of_prime_numbers)
