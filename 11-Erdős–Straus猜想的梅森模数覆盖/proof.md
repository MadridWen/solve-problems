# 梅森模数能处理多少个质数？

记 $H$ 为存在下述参数的质数 $p$ 的集合：

$$
q=2^m-1,\quad m\ge2,\quad h=(q+1)/4,\quad
s\mid h,\quad t\mid h,\quad q\mid(p+4st),\quad s,t>0.
$$

这里 $q$ 无须是质数。本文证明，$H$ 的补集在质数中有相对自然密度

$$
\delta=\frac14\prod_{\ell\ \text{为奇质数}}
\left(1-\frac{\ell}{\varphi(2^\ell-1)}\right),
\qquad 0.0976488910\le\delta\le0.0976488971 .
$$

$\varphi(d)$ 表示在 $1,\ldots,d$ 中与 $d$ 互质的整数个数。相对自然密度的分母是 $\pi(x)$，即不超过 $x$ 的质数个数。

## 1. 从一个整除条件得到三个分母

沿用 Chamberland 的参数，令 $r=(p+4st)/q$ 为正整数，$a=hr-st$，$b=hp$，$c=ab/(st)$。由 $q=4h-1$ 可得 $4a=p+r$，从而 $a>0$。又有 $ha=h^2r-hst$，而 $s,t$ 都整除 $h$，故 $st\mid h^2$、$st\mid ha$，于是 $c$ 也是正整数。现在直接通分：

$$
\frac1a+\frac1b+\frac1c
=\frac{hp+a+st}{ahp}
=\frac{p+r}{ap}=\frac4p .
$$

因此 $H$ 中的每个质数确实满足原猜想。后面的计数只针对这里选定的 $q$。[Chamberland，定理 1 与猜想 2](https://math.colgate.edu/~integers/aa42/aa42.pdf)

## 2. 所有模数的余数判据

设 $M_m=2^m-1$，则 $h=2^{m-2}$。写 $s=2^u,t=2^v$，其中 $0\le u,v\le m-2$。覆盖条件就是 $p\equiv-2^{2+u+v}\pmod{M_m}$。

- 当 $m=2$ 时只有 $s=t=1$，唯一的余数是 $2\bmod 3$。
- 当 $m\ge3$ 时，指数 $2+u+v$ 取遍从 2 到 $2m-2$ 的整数，共 $2m-3\ge m$ 个。由于 $2^m\equiv1\bmod M_m$，覆盖的余数恰好为 $-2^j\bmod M_m$，其中 $0\le j<m$。这些余数互异，因为 $1,2,\ldots,2^{m-1}$ 中的各个 2 的幂都小于 $M_m$。

若 $d\mid m$ 且 $d\ge3$，则 $M_d\mid M_m$。模 $M_m$ 命中的数在模 $M_d$ 下也会命中，因为负的 2 的幂模 $M_d$ 仍为上述余数之一。每个 $m\ge3$ 要么有奇质因子，要么是 4 的倍数。从而**只须保留 $m=2,4$ 及所有奇质数指数**。这些指数原本就在候选中，故简化前后覆盖集合完全相同。

还有一个与输入大小有关的截止条件。对 $m\ge3$，最小的非负命中余数为 $M_m-2^{m-1}=2^{m-1}-1$。一旦这个数大于 $p$，当前以及更大的指数都不可能命中。例如对 $p=79$，简化后只需检查 $q=3,15,7,31,127$；79 的余数分别为 $1,4,2,17,79$，均未命中。附带的程序以原始因数对也检查了所有小于 79 的质数。

## 3. 有限组模数的精确密度

模 15 的八个可逆余数为 $1,2,4,7,8,11,13,14$。其中模 3 余 2 的有 $2,8,11,14$，而 $m=4$ 能命中 $14,13,11,7$。两组条件都避开的恰为 $1,4$，占 $2/8=1/4$。

对奇质数 $\ell$，模 $M_\ell$ 恰有 $\ell$ 个命中余数，均与模数互质。对不同奇质数指数，这些模数两两互质，且均与 $15=M_4$ 互质。这是因为 $\gcd(2^u-1,2^v-1)=2^{\gcd(u,v)}-1$，该式可对指数反复做欧几里得算法得到。

取固定整数 $K\ge3$，只保留基准模数 3、15 和奇质数指数 $\ell\le K$。中国剩余定理说明，各模数的可逆余数可以自由组合。固定模数的等差数列素数定理说明每个可逆类在质数中的密度相同。整除有限模数乘积的质数只有有限个，因此避开这些条件的质数密度为

$$
D_K=\frac14\prod_{3\le\ell\le K,\ \ell\ \text{为质数}}
  \left(1-\frac{\ell}{\varphi(M_\ell)}\right).
$$

[等差数列中的素数分布](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem)

## 4. 为什么可以取无限乘积

先给出一个初等估计。若质数 $v\mid M_\ell$，则 2 模 $v$ 的乘法阶整除质数 $\ell$ 且不等于 1，故为 $\ell$。由费马小定理 $\ell\mid v-1$。因为 $v,\ell$ 都是奇数，$v\ge2\ell+1$。又因 $M_\ell<2^\ell$，其不同质因子的个数至多为 $\ell$。由 $\prod(1-u_i)\ge1-\sum u_i$（$0\le u_i\le1$）可得

$$
\frac{\varphi(M_\ell)}{M_\ell}
=\prod_{v\mid M_\ell,\ v\ \text{为质数}}(1-1/v)
\ge 1-\frac{\ell}{2\ell+1}>\frac12.
$$

所以 $\ell/\varphi(M_\ell)<4\ell/2^\ell$，这些项的和收敛。各乘积因子都为正：由上界的前一步 $\varphi(M_\ell)>M_\ell/2\ge\ell$ 对 $\ell\ge3$ 成立。因此整个无穷乘积为正。

还要控制随 $x$ 增长而新出现的模数。令 $T_K(x)$ 为 $p\le x$ 中被某个奇质数指数 $\ell>K$ 命中的质数个数。把这些指数分成两组：

1. 若 $M_\ell\le\sqrt{x}$，Brun–Titchmarsh 不等式给出每个命中余数的质数个数至多为 $2x/(\varphi(M_\ell)\log(x/M_\ell))\le 4x/(\varphi(M_\ell)\log x)$。每个模数共有 $\ell$ 个余数。
2. 若 $M_\ell>\sqrt{x}$，按第 2 节，只须考虑 $2^{\ell-1}-1\le x$，即 $\ell\le1+\log_2(x+1)$。每个余数至多含 $x/M_\ell+1\le\sqrt{x}+1$ 个正整数。这些指数的余数总数为 $O((\log x)^2)$，故命中的质数总数至多为 $O(\sqrt{x}(\log x)^2)=o(\pi(x))$。

用 $\pi(x)\sim x/\log x$ 除以上界，得到

$$
\limsup_{x\to\infty}\frac{T_K(x)}{\pi(x)}
\le4\sum_{\ell>K,\ \ell\ \text{为质数}}\frac{\ell}{\varphi(M_\ell)}
\xrightarrow[K\to\infty]{}0 .
$$

遗漏全部模数的计数与遗漏有限组的计数，差至多 $T_K(x)$。先令 $x\to\infty$，再令 $K\to\infty$，可得实际遗漏密度存在且等于 $\lim D_K=\delta$。[Brun–Titchmarsh 不等式的陈述，第 3 节](https://link.springer.com/article/10.1007/s40993-022-00339-4)

## 5. 严格数值区间

用有理数精确计算 $D_{31}$。舍去的项满足

$$
\sum_{\ell>31,\ \ell\ \text{为质数}}\frac{\ell}{\varphi(M_\ell)}
<4\sum_{n>31}\frac{n}{2^n}
=\frac{4(31+2)}{2^{31}}=B.
$$

于是 $D_{31}(1-B)\le\delta\le D_{31}$。将两端向外舍入便得到开头的区间。[复算脚本](verify.py) 同时给出一百万以内逐质数的核验结果。精确的极限来自第 3、4 节，有限样本只用于对照实现与推导。

**尚待解决的问题。** 对约 9.76489% 被遗漏的质数，梅森模数全部失效。允许 $h$ 含奇质因子后，一部分遗漏能被处理（如正文中的 79）。这里的论证尚不能保证其他模数覆盖每一个遗漏，也没有给出原猜想的反例。
