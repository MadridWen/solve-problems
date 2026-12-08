# 05 · 九路径森林燃烧猜想

**九条路径的阈值为 $L_9=78$。** 设森林有九条互不相连的路径，共 $N$ 个顶点。如果每条路径至少有 78 个顶点，就能在 $\lceil\sqrt N\rceil$ 轮内烧完。把 78 换成 77 就有反例。每轮可点燃一个新顶点，先前点燃的火向相邻顶点扩散一步。

这项计算机辅助证明也解决了 Tan 和 Teh 的**猜想 2.7 在 $n=9$ 时的完整情形**。在论文采用的平方总阶数 $N=m^2$ 下，只要最短路径至少有 68 个顶点，作者的计数判据就能精确判断这九条路径能否在 $m$ 轮内烧完。任意路径条数的一般猜想仍然开放。本研究使用了 AI 辅助，尚未经过独立人工审阅，首证优先权未确认。[原论文，定义 2.3、2.5 及猜想 2.7](https://dmtcs.episciences.org/en/articles/12709/download)

## 为什么 77 不够

取五条长度 77、四条长度 114 的路径，共 $841=29^2$ 个顶点。要在 29 轮烧完，每个火源都必须用满容量，容量依次为 $57,55,\ldots,3,1$。一条长度 77 的路径需要奇数个火源，一个最多只能烧 57 个顶点，所以至少要三个。长度 114 的路径需要偶数个，两个最多烧 $57+55=112$ 个，所以至少要四个。总共至少需要 $5\times3+4\times4=31$ 个火源。

## 怎样判定最短长度为 68 到 77 的情形

对每条长度 $l$，计算奇偶性与 $l$ 相同、且满足 $l\le t(2m-t)$ 的最小正整数 $t$，记作 $B_m(l)$。式子右侧是最大的 $t$ 个火源容量之和。把九个 $B_m(l)$ 相加，超过 $m$ 就烧不完。小于或等于 $m$ 就一定烧得完。后一个方向是本题需要证明的部分。

按长度多重集计，最短长度至少为 68、总和为平方、却无法按时烧完的森林**恰好有 43,400 个**，全部出现在 $25\le m\le35$。有限核验覆盖 766,871,255 个关键实例。全部 14,591 个关键域内的失败都有计数障碍。对于可从较小森林延伸得到的其余实例，证明单独处理从有障碍变为无障碍的 207,436 条延伸边。第 36 层没有计数障碍，此后由归纳覆盖任意大的轮数。[证明](proof.md) · [逐层计数表](counts.tsv)

原论文定理 1.3 给出 $L_8\ge68$，所以这里覆盖了原猜想要求的所有九路径森林。该定理还给出，九路径的计数障碍中最短路径最多长 77。此前网页 *Eight Streets on Fire* 报告了八路径的精确阈值，并列出九路径的预测值 78。[Tan–Teh 2024](https://doi.org/10.46298/dmtcs.12709) · [Eight Streets on Fire](https://www.wolframcollatzmahler.com/eightstreets/index.html)

## 复核

从本目录运行以下命令。完整计算使用 Python 3.11+ 标准库及支持 C++17 的 g++ 或 clang++。脚本在临时目录编译两个验证程序，并与独立计数和每一行已保存结果比较。

```sh
python3 reproduce.py
```

[关键实例程序](verify_critical.cpp)可以一次证明共享同一前缀的许多种长度组合。未被覆盖的组合会退回逐例分割。[延伸程序](verify_extensions.cpp)枚举每个障碍父森林和每种不同长度的延伸。[独立计数](count_obstructions.py)用整数动态规划清点整个平方和层及关键域。此前 11 月 30 日的较小范围实验记录保存在 [results.txt](results.txt)。原有的 `verify.cpp` 和 `count.py` 命令仍可复算那些历史结果。

## Lean 证书复核

[归纳文件](NinePathInduction.lean)的 `noObstructionAt36` 证明第 36 层计数无障碍。`all_rounds` 原有的两个有限前提由新的 `all_rounds_of_remaining` 缩小到下表中的范围。图燃烧与奇数分割之间的等价仍见书面证明和原论文。

| 范围 | Lean 独立核验结果 |
| --- | --- |
| 子集和 | `subsetSums_correct` 证明第 0 位初始化与逐项左移、按位或的递推。`subsetSumsBounded_bit` 证明逐步截断保留位宽内的所有查询结果。`two_path_complement` 从第一个目标的可达位和总和恢复两条路径的分割。[证明](NinePathPartition.lean) |
| 分割证书 | `checkPartition_splitAt` 和 `checkRegion_splitAt` 将通过检查的逐例掩码和共享后缀证书转换为现有的 `SplitAt`。[检查器](NinePathCertificate.lean) |
| 关键实例 | `criticalAt25` 覆盖第 25 层的 94 个关键实例，核验 92 个分割和 2 个计数障碍。`criticalRegionAt30` 覆盖排序后以 `[70, 70, 72, 84, 112]` 开头的 34 个关键实例。第 35、36 层关键域为空。[覆盖证明](NinePathFinite.lean) · [实例核验](NinePathPilot.lean) |
| 障碍父例的延伸 | `extensionsFrom25` 证明父轮数 25 时所有障碍父例的延伸仍有障碍。`extensionsFrom26` 用 Lean 证明的计数上界剪枝、独立枚举父例和延伸，并核验 C++ 导出的 313 个无障碍子例。[覆盖证明](NinePathFinite.lean) · [实例核验](NinePathPilot.lean) |
| 仍由 C++ 承担的有限前提 | `RemainingCriticalCases` 为第 26–34 层的关键实例，排除已验证的第 30 层前缀。`RemainingExtensions` 为父轮数第 27–35 层的无障碍延伸。[定理签名](NinePathPilot.lean) |

共享证书以掩码位 $i$ 表示容量 $2i+1$。固定前缀可以由一组掩码覆盖整个区域。树的每个分支按 Lean 计算出的可行首长度排列。余下两条路径时，用 149 位子集和重算结果，证书无需为每一对长度存放分割。余下三条路径时，一个首长度可以附带多个掩码，Lean 核验它们所得的可达位并集覆盖全部第二长度。检查器重新计算范围、掩码分割和位集，C++ 计数及搜索剪枝不参与定理推导。现有导出模式覆盖整块可共享区域及逐例证书。完整关键域将共享子树、计数障碍和逐例回退混用的导出与重放尚未完成。

在本目录用 Lean 4.19.0 和标准库即可重放已提交的证书。

```sh
(
  set -e
  build=$(mktemp -d)
  trap 'rm -rf "$build"' EXIT
  export LEAN_PATH="$build"
  for module in NinePathInduction NinePathPartition NinePathCertificate NinePathFinite NinePathPilotData NinePathPilot
  do
    lean -s 65536 -o "$build/$module.olean" "$module.lean"
  done
)
```

运行 `python3 generate_pilot.py | diff - NinePathPilotData.lean` 可比较 C++ 重新导出的数据与已提交证书。实例通过 `decide +kernel` 重放。`#print axioms` 显示结论仅用到 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。全轮数结论仍有上表所列的两个显式命题前提。

[原 Lean 文件](NinePaths.lean)另行核验五条 77 加四条 114 的分割反例，以及最短长度 78 时的有限归约。在仓库根目录执行 `python3 scripts/check_lean_supplements.py 05` 可复核原文件。
