# 27 · Subtract 2, divide by 3 or 4

[中文](README.md) · [Lean](../scripts/imark_26_27/TwoStones.lean) · [Python](../scripts/imark_26_27/check_two.py)

From a heap subtract two stones or divide a positive heap exactly by 3 or 4. The player unable to move loses. We prove that **18 is the sharp convergence bound**, as suggested by the experimental column of Table 1 for $S=\{2\},D=\{3,4\}$ in Nivasch and Rubinstein, [A convergence technique for the game i-Mark](https://arxiv.org/pdf/2503.23196#page=8). The proof column is blank.

Write $G(n)$ for the least nonnegative integer missing from the legal follower values. A zero position is P and all others are N. A position is P iff all its followers are N. Choose any nonnegative guesses at $s,s+1$, with $s\ge0$. As in §2, for $n\ge s+2$ set

$$
H(n)=\operatorname{mex}\bigl(\{H(n-2)\}\cup\{G(n/d):d\in\{3,4\},\ d\mid n\}\bigr).
$$

Division always uses true values. Mark a positive index if some division leads to P. At a marked index every trial has a positive value. If the next index of the same parity is unmarked its trial value must be zero, so agreement with the true sequence is permanent along that parity.

Odd P positions are exactly $1\bmod4$ by induction from 1, since subtracting 2 and dividing by 3 when legal both exchange odd residue classes modulo 4. Thus every seven consecutive odd indices contain a marked index ($3\bmod12$) followed by an unmarked one.

## Three incompatible N positions

We show that for every $t\ge0$ at least one of $12t+10,16t+14,16t+16$ is P.

First suppose $12t+10$ is N. Its only follower $12t+8$ is P, so $12t+6$ and $3t+2$ are N. We claim $4t+2$ is P. Otherwise $12t+6$ can reach P only by subtraction. Thus $12t+4$ is P, making $3t+1$ and $12t+2$ N. The latter can only subtract, so $12t$ is P.

For $t=0$ this contradicts 1 being P since $3t+1$ is N. For $t>0$ division by 4 from $12t$ makes $3t$ N too. None of $3t,3t+1,3t+2$ can be 1 modulo 4, so $t\equiv2\pmod4$. Now $3t-1$ is P and $12t-4$ is N by division by 4. Hence $12t-2$, which can only subtract, is P. This contradicts $12t$ being P and proves the claim.

Suppose all three displayed positions are N. Then $4t+2$ is P and $4t+4$ is N. From $16t+16$ neither subtraction nor division by 4 reaches P. Therefore $t\equiv2\pmod3$ and $(16t+16)/3$ is P. Subtracting 2 shows that $(16t+10)/3$ is N. Now $16t+14$ can only subtract, so $16t+12$ is P and $16t+10$ is N. This last position must reach P by subtraction, since its only division goes to N. Thus $16t+8$ is P, impossible because its quarter $4t+2$ is P.

## Nine even indices

Consider nine consecutive even indices beginning at $l$. Their first eight include $p\equiv4\pmod{16}$, marked by division by 4. If no mark disappears then $p+2$ must be marked by division by 3, giving $p\equiv4\pmod{48}$. Since $p+6$ allows neither division, it must lie beyond this window. Hence $l+12\le p\le l+14$ and $p=48t+52$ for some $t\ge0$.

The index $p-2$ is unmarked. All earlier indices in the window must therefore be unmarked too. Dividing $p-12$ by 4 and $p-10,p-4$ by 3 gives three N positions $12t+10,16t+14,16t+16$ in contradiction with the lemma.

For any offset $i\ge18$, all nine offsets $i-16,i-14,\ldots,i$ are computed after the seed. The mark must disappear somewhere, forcing agreement at $i$. At start 3 the legal seeds $(0,0)$ and $(0,1)$ give respectively $(2,0,0)$ and $(1,0,0)$ at offsets 17 through 19. Hence 17 cannot suffice.

## Verification

Run from the repository root with Lean 4.36.0 and Python 3.9+.

```sh
lean +leanprover/lean4:v4.36.0 scripts/imark_26_27/TwoStones.lean
python scripts/imark_26_27/check_two.py
```

The shared file proves `mex_spec`, uniform convergence (`upper18` and `correct`) and the legal sharpness witness (`lower18`). Python independently propagates sets of possible values for all legal seeds at starts 0 through 1,000,000 and compares the bounded-lookback evaluator with direct recursion through 10,000.

A search on 2026-12-29 found no prior proof of this table entry. The argument awaits independent review.
