# 三角棋盘与六角棋盘的无攻击车摆法

把正六边形小格铺成一个大三角形。在格子上摆“车”，同一条直线上的两辆车会互相攻击，直线有三个方向。摆到最多时，削去棋盘的三个角，会损失多少种摆法？

**如果三角形每边有 $3n-2$ 格，削到中央每边有 $n$ 格的正六边形，一种也不会损失。** 事实上，两块棋盘上的最优摆法逐个相同。按照 OEIS A350191 对棋子图案的旋转、镜像去重，得到条目猜想的等式，对每个整数 $n\ge1$ 都成立：

$$
A350191(3n-2)=A309260(n).
$$

![边长 10 的三角棋盘，浅绿色中央六角棋盘保留了全部七辆车](example.svg)

图中每个圆点代表一辆车。边长 10 的三角棋盘最多放 7 辆。灰色三角区内的任意一格一旦放车，就无法凑够 7 辆。此时有 28 种固定坐标的摆法，旋转、镜像去重后剩 5 种。若只允许保持三角形外框不动的对称变换，则有 6 种，这对应另一个条目 A350041。

## 证明和复核

- [完整初等证明](proof.md) 从连续整数的和推出三个方向上必须用到哪些线，再证明两块棋盘上的去重规则一致。
- [独立枚举程序](verify.py) 分别从完整三角形和正六边形搜索，直接比较两组坐标集合。在本目录运行 `python3 verify.py` 即可复现，无第三方依赖。

| 六角形边长 | 三角形边长 | 最多车数 | 固定坐标摆法 | 图案去重 | 仅按三角形外框去重 |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 4 | 3 | 2 | 1 | 1 |
| 3 | 7 | 5 | 6 | 1 | 1 |
| 4 | 10 | 7 | 28 | 5 | 6 |
| 5 | 13 | 9 | 244 | 29 | 46 |

## Lean 形式化验证

[RookBoards.lean](RookBoards.lean) 使用 Lean 4.35.0-rc2 自带的标准库。令 $r=n-1$。代码用三个非负整数表示一个格子，用三个行号分别无重复来定义互不攻击。最优的定义要求车数至少与任意合法摆法一样多。

| 定理 | 验证内容 |
|---|---|
| `size_le`、`witness_attains` | 上界为 $2r+1$，并对所有 $r$ 构造出达到上界的摆法。 |
| `same_placements` | 同一组坐标在三角棋盘上最优，当且仅当它在中央六角棋盘上最优。 |
| `same_symmetries`、`hex_equivalence` | 轴置换及整体反号表示旋转和镜像，任意重排表示棋子无标号。允许平移来匹配最优图案时，各方向占满的行号迫使平移量为零。 |
| `same_classes`、`common_finite_count` | 两边的对称类别类型相等，且存在同一个自然数 $k$，使两边都与 $\{0,\ldots,k-1\}$ 一一对应。 |

在此目录运行以下命令即可复核。`lean-toolchain` 为 elan 指定版本。

```sh
lean -DwarningAsError=true -o RookBoards.olean RookBoards.lean
LEAN_PATH=. leanchecker -v RookBoards
LEAN_PATH=. leanexport RookBoards -- RookBoards.common_finite_count RookBoards.hex_equivalence > rook-proof.ndjson
lean4lean --import rook-proof.ndjson
```

本次检查中源码零警告通过，`leanchecker` 重放了该模块。`lean4lean` 对上述导出证明及其依赖独立检查了 3075 项声明。逐条审计 13 个公开定理后，公理依赖只出现 `propext`、`Classical.choice`、`Quot.sound`，没有 `sorryAx`。上表中的具体摆法数由 Python 枚举，Lean 证明的对象是对所有半径成立的计数相等命题。

## 出处与结论范围

2026-11-30 检索时，Václav Kotěšovec 的 A350191 条目仍将上述等式列为猜想，作者还给出了区分两种去重方式的示意图。三角棋盘的最大车数已有文献证明。本文给出特定边长族上两种棋盘摆法及其对称类的直接对应；未查到单独证明此条目等式的文献，首证优先权未经确认。书面证明由 AI 辅助完成，Lean 已检查上述形式化命题。三坐标棋盘和网格对称与 OEIS 文字定义的对应关系尚未经人工审阅。

- [OEIS A350191 · 原猜想](https://oeis.org/A350191) · [作者给出的边长 10 示例](https://oeis.org/A350191/a350191.pdf)
- [OEIS A309260 · 六角棋盘的计数定义](https://oeis.org/A309260) · [OEIS A350041 · 保持三角棋盘外框的对称计数](https://oeis.org/A350041)
- Blackburn、Panoui、Paterson、Stinson，*Honeycomb Arrays*（2010）。定理 1 讨论三个方向各占据连续若干行的点集如何落入正六边形；定理 4 汇总任意边长三角棋盘的已知最大车数。[论文全文](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_17/PDF/v17i1r172.pdf)
