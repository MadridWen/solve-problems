# 第 04 题：有限区间的无模 2 同余覆盖

Gerry Myerson 问，对于每个整数 $n\ge 17$，能否用有限个同余类恰好覆盖 $\{1,\ldots,n\}$，要求模数互不相同且至少为 3，每个同余类至少覆盖区间内两个数？ [MathOverflow 原帖第二问](https://mathoverflow.net/a/499017)

**答案是能。** 当 $17\le n\le113$ 时，给出逐个长度的证书。当 $n\ge114$ 时，可以进一步保证**每个模数都是 3 的倍数**。证明先用倍增构造模数都不能被 3 整除的覆盖，再按模 3 分组，把这套覆盖与较短的全 3 倍数覆盖拼起来。两套覆盖的模数在扩张后依然互不冲突，因此强归纳覆盖所有剩余长度。

例如，当 $n=17$ 时，下表的命中集合恰好把 $1$ 到 $17$ 分成七组。

| 同余类 | 区间内命中的整数 |
| --- | --- |
| $x\equiv 3\pmod 4$ | 3、7、11、15 |
| $x\equiv 4\pmod 5$ | 4、9、14 |
| $x\equiv 6\pmod 7$ | 6、13 |
| $x\equiv 0\pmod 8$ | 8、16 |
| $x\equiv 1\pmod 9$ | 1、10 |
| $x\equiv 2\pmod {10}$ | 2、12 |
| $x\equiv 5\pmod {12}$ | 5、17 |

- [proof.md](proof.md) 给出扩张引理、归纳证明、证书格式和相关文献。
- [certificates.json](certificates.json) 保存 288 条基础证书，其中 151 条各包含一对模数互不相交的覆盖。
- [verify.py](verify.py) 用 Python 3.10 及以上版本的标准库核验全部证书，也能构造任意给定长度的覆盖。
- [find_certificates.py](find_certificates.py) 可用确定性的精确覆盖搜索重新生成证书。

在本目录运行：

~~~sh
python3 verify.py
python3 verify.py --through 10000
python3 verify.py 2026
~~~

第一条命令核验全部证书，并逐个检查长度 17 到 1000 的构造。一般结论由证明中的归纳给出。

## Lean 验证范围

对所有 n ≥ 17，一基区间可用互异的模数精确覆盖，每个模数至少为 3 且每条规则至少命中两点。对 n ≥ 114，所有模数还可取为 3 的倍数。程序读取原题的 certificates.json，Lean 内核核验 363 个基础覆盖，再以归纳推广到所有长度。 [Lean 源码](IntervalCovers.lean)

在仓库根目录执行 `python3 scripts/check_lean_supplements.py 04` 可重新编译并用内核重放。依赖安装步骤见[仓库说明](../README-zh.md#lean-形式化验证)。
