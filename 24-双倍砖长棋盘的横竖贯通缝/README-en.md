# 24 · Faults in both directions on strips of height twice the bar length

[中文证明](README.md)

Tile a fixed $2k\times n$ grid with rotatable unit-width bars of length $k\ge2$. A fault is an internal grid line crossing no tile interior. With no horizontal faults and exactly $f$ vertical faults, how narrow can the board be?

**Result.** There is no solution for $f=0$. For every $f\ge1$ the minimum width is $k+f$ and exactly $(f+1)(k-1)$ tilings attain it.

## Proof

Split at every vertical fault into $f+1$ nonempty blocks. Label each vertical bar by the number of rows above it. A label strictly between 0 and $k$ crosses the horizontal midline.

Before the first such bar in a block, each half independently advances by a single vertical bar or a stack of $k$ horizontal bars. Indeed, when a half starts a fresh column, a horizontal start in any row forces all rows of that half to start horizontally unless a bar crosses the midline. The first crossing requires both halves to be free, hence must occur in column one of the block.

Its two outer strips each have height below $k$ and start with horizontal bars. The middle $k$ rows advance together by steps of 1 or $k$ while the outside is occupied. Whenever the outer strips become free before the middle, they must again start horizontally. Simultaneous freedom ends the block. Thus this crossing label is the only label in the block.

The topmost and bottommost internal lines require labels 0 and $k$ respectively. These cover everything except the midline, which requires a crossing label. Hence we need at least two blocks. A crossing block has width at least $k$ because of the outer strips. Equality in the bound $n\ge k+f$ forces one such block of width $k$ and $f$ single columns. Its middle rows are filled vertically and every single column supplies both endpoint labels. Choose the crossing block's position and its label. All choices work.

## Joint enumeration

For a single prescribed label the outside rows advance in steps of $k$. The first vertical bar must be at the start, and the $k$-th vertical bar gives the first simultaneous boundary. Each of the $k-1$ gaps may contain any number of horizontal stacks. This gives $W=x^k/(1-x^k)^{k-1}$ by width.

Write $a_n=[x^n](1-x-x^k)^{-1}$ for the half-board count. Pairing halves and splitting at their common boundaries gives $V=1-1/(\sum_{n\ge0}a_n^2x^n)$ for blocks preserving the midline. For permitted labels $S\subseteq\{0,\ldots,k\}$ the block series is $V+(|S|-2)W$ if both endpoints are allowed, and $x^k+|S|W$ otherwise. Raise to power $f+1$ and apply subset inclusion-exclusion to recover exact label sets. Each label $i$ removes lines $i+1$ through $i+k-1$. The Chinese note includes the reduced six-term formula.

Run `python verify.py` with Python 3.10+ to compare against direct enumeration on 114 board sizes. The half-board identity appears in [Aggarwal, Koley and Ram, Proposition 2.1](https://arxiv.org/abs/2604.21852). See the Chinese note for further references. This is a self-posed refinement with an AI-assisted proof. Priority and independent human review remain unverified. No Lean formalization is included.
