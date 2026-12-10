# Exact period on four branching levels in Node-Kayles

[中文证明、起点表与文献](README.md)

In normal-play Node-Kayles, a move deletes a vertex and all its neighbors. Write $T_{(1^h,a,b,c,d)}$ for the level-regular tree with a handle of $h$ unary levels followed by four levels of branching numbers $a,b,c,d$. For all $a,b,c\in\{1,2\}$ and positive integers $d$, its Grundy number has **least eventual period 34** as a function of $h$. The sharp common onset is 311. With $(a,b,c,d)=(2,1,1,2)$ the values at $h=310$ and $344$ are 8 and 14. This establishes part of the leading-run case of Songsuwan's Conjecture 3. The conjecture also asks about unrestricted branching sequences and trailing runs of unary levels. [Original paper](https://arxiv.org/html/2512.24221v2)

Songsuwan's Leaf-Pair Lemma reduces positive $d$ to 1 or 2. Closing the 16 resulting rooted cores under moves that preserve the root gives 122 states. We evaluate every legal option by the mex rule, using XOR for disconnected components. We also enumerate all 2,278 unordered rooted trees of height at most four in which every vertex has at most two children. This set is closed under moves that preserve the root. The verifier checks every instance of the author's Theorem 3.1 at common start 500, totaling 200,464 equalities. These trees have exactly 1,956 distinct complete sequences, every one of least eventual period 34. The uniform onset 500 is sharp for this larger family; one tree has values 2 and 6 at lengths 499 and 533. Scanning the earlier values gives the 16 exact onsets, and each repeating block fails to be invariant under cyclic shifts of 1, 2 and 17, excluding all proper divisors of 34.

Run `python3 verify.py` with Python 3.9 or later. A second, direct search on vertex masks checks 340 graphs of order at most 13. The detailed proof, all onsets and the comparison with earlier work are in the Chinese report. AI-assisted and awaiting independent human review.

## Lean verification

With Lean 4.19.0, run the following commands in this directory.

```sh
build=$(mktemp -d)
lean -o "$build/NodeKayles.olean" NodeKayles.lean
LEAN_PATH="$build" lean NodeKaylesFork.lean
```

The kernel checks the path mex rule through 173 vertices, and the proof extends it to all lengths. For the all-unary core it proves least eventual period 34 and earliest onset 47. For the genuinely branching core $(1,1,1,2)$, a separate file models its hub, two leaves and a long arm by integer coordinates. It proves the surviving vertex and edge sets for every move and checks the unique solution of the resulting mex/XOR recurrence. Applied to these positions, the usual Sprague–Grundy disjoint-sum theorem gives least period 34 and earliest onset **308** in the report's $h$ coordinate. [Path and general window](NodeKayles.lean) · [Fork](NodeKaylesFork.lean)

The general finite-window implication is proved from the legal-option recurrences by induction. Beyond the two explicitly treated families, the concrete rooted-tree encoding, the 2,278-state enumeration, the individual window equalities and their sharp onsets still rely on the mathematical argument and Python verifier.

From the repository root, run `python3 scripts/lean_19_23/check.py` to rebuild the full batch in dependency order, replay its declarations and audit theorem dependencies. [Verification script](../scripts/lean_19_23/check.py)
