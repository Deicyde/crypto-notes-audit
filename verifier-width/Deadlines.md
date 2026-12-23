# Note 165 · Two identical time words can give different answers

A verifier with a narrow word can recover information about the time limit from the **length of the whole input**, even after both numbers wrap around. In a concrete example the original machine first accepts after $2^{65536}+1$ steps. A verifier using only the narrowest allowed words distinguishes that deadline from an earlier one with the very same time word. The alternative in-memory interface makes this impossible for every verifier of that width.

This refines finding 16. The earlier examples could ignore the deadline. Here the answer depends on it. The difference only appears on the enlarged domain of the two [Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L64). The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L34) requires power-of-two deadlines and [enough space for all arguments](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L23-L25). The [strengthened Lean proofs and simulation review](Review.md) explain why the time separation survives.

## What can be observed

Write $n$ for the [input length in words](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L22-L43), $\lambda=\lfloor\log_2 n\rfloor+1$, $c$ for the verifier's width multiplier, $W=2^{c\lambda}$ for its number of addresses, $N=n^d$, $L=\log^* n$ and $m(t)=\lceil Ct/\log^* t\rceil$. Fix $x$ and the verifier. The answer at $t$ means that a certificate $y$ of that length passes for every test name $u<W$.

* [In memory](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L64-L97), the initial registers contain $n,t,u$ reduced modulo $W$. The cells contain $x$ followed by as much of $y$ as fits.
* In the separate-array [library](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L68-L94), the input is $[n,t]$ followed by $x,y,[u]$. Only addresses below $W$ can be read. A separate length instruction returns $(n+m(t)+3)\bmod W$. The [word length](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L25-L42) used by the theorem depends on the original $n$.

Suppose $m(t),m(t')\ge W$. In memory it suffices that $t\equiv t'\pmod W$ for both answers to agree. In the library additionally require $m(t)\equiv m(t')\pmod W$. Indeed, for each certificate at one time, copy its visible prefix into a certificate at the other time and pad the rest arbitrarily. That single choice works simultaneously for every $u$. In the library the final $u$ is inaccessible. In memory match the register $u$ exactly. Each pair of executions has identical observations at every step. The budgets $K m$ can differ, but the theorem requires a verdict by the smaller budget on the corresponding run, and terminal states persist. The reverse mapping is identical. For $C=0$ every certificate is empty, so matching $t$ and $u$ suffices directly.

## A general prohibition on late first acceptance

Suppose a witness exists with $c<d$ and put $A=W(L+1)$. For every sufficiently large $n$ and every input of that length we have the following bounds on the first acceptance of the source.

| Interface | Impossible first acceptance times |
|---|---|
| In memory | $(A,N]$ |
| Library | $(A,N-A]$ always, and $(A,N]$ except at $O_c((\log^* X)^2)$ lengths through $X$ |

Here the budget runs over **all integer deadlines** from $n$ to $N$. The source's acceptance by time $t$ is monotone, since both [execution rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L81-L94) preserve [terminal states](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L64-L81). The verifier equivalence transfers this monotonicity to its answers even when certificate lengths decrease.

For fixed $d$ and sufficiently large $n$, $N\le 2^n$ and $N/A\to\infty$, since $W\le(2n)^c$. Throughout the deadline range $\log^*t$ is $L$ or $L+1$. Thus for $t\ge A$ every positive $C$ gives $m(t)\ge W$. For the in-memory case compare $t$ and $t+W$ throughout $[A,N-W]$. Monotonicity fills every intervening interval.

For the library, let $T_0=1$ and $T_{i+1}=2^{T_i}$, so $T_{L-1}<n\le T_L$. Choose $a=WL$ if $\log^*(WL)=L$, and $a=A$ otherwise. Then $n\le a\le A$, and $a$ is a multiple of $W\log^*a$. In particular $a$ and $m(a)$ are multiples of $W$ and $m(a)\ge W$ for $C\ge1$.

Take $B=N$, except when $0<N-T_L\le A$, in which case take $B=T_L$. Put $p=W\log^* B$. The interval $[B-p,B]$ lies in a single log-star level. Indeed, if $B>T_L$ then $B-T_L>A\ge p$. Otherwise $B-p\ge N-2A>n>T_{L-1}$ for sufficiently large $n$. Thus $B$ and $B-p$ have equal observations, as the certificate lengths differ by $CW$. Between them lies $b=p\lfloor B/p\rfloor$. Both $b$ and $m(b)$ are multiples of $W$, giving the same answer at $a$ and $b$. Monotonicity joins these intervals and rules out first acceptance in $(A,B]$.

In the exceptional case put $z=T_L^{1/d}$. Since
$$
 (n-z)n^{d-1}\le n^d-z^d\le W(L+1),
$$
we have $0<n-z\le2^c(L+1)$, using $c\le d-1$. For each $L$ the exceptional integers lie in one interval of that length. Summing over $L\le\log^* X$ proves the stated count. This is an upper bound on how many lengths could escape the prohibition.

## The exceptional case really occurs

Set $d=2$, $c=C=1$. Consider **one fixed source program** selecting all lengths
$$
 L+1=3\cdot 2^k,\qquad k\ge1,\qquad j=T_{L-1}/2,\qquad n=2^j+1 .
$$
At these lengths $W=2^{j+1}$, $T=T_L=(n-1)^2$, $n^2=T+W+1$, and $\log^*n=L$. The source first accepts at $T+1$ on every such input. It rejects other lengths. A concrete implementation is given below.

A library verifier reads only $n$, the time cell and the total length. Subtracting $n+3$ from the last value recovers $m\bmod W$. On selected lengths the verifier accepts exactly when
$$
 R=(L m-t)\bmod W\ \ge L .
$$

* Up to and including $T$, $\log^*t=L$. The ceiling gives $0\le Lm-t<L$.
* Write $t=T+v$ for $1\le v\le W+1$ and put $\ell=L+1$. Then $e=\ell m-t$ lies in $[0,L]$. Since $T/W=2^{j-1}$ and $j-1\ge k$, the fractional part of $T/(W\ell)$ is $1/3$ or $2/3$. Adding $v/(W\ell)$ and rounding $m$ up adds at most $1/6+2/W$ to $m/W$. There is no wrap in this fractional part. Hence $W/3\le m\bmod W\le5W/6+2$. We have $L<W/6-2$ already at the first selected length and throughout the family, since $j=T_{L-1}/2\ge L$. Therefore $R=(e-m)\bmod W$ is at least $W/6-2>L$.

The source and verifier test the length by checking that $n-1$ is a power of two, computing its exponent $j$ by shifting, and iterating $r\mapsto2^r$ from 1 until reaching or passing $2j$. A zero after a shift detects overflow and rejects. If equality occurs after $h$ iterations, test that $h+2$ is three times a power of two of exponent at least one. The test costs $O(\log n)$ steps, hence $O(m)$ for all deadlines, with finitely many small sizes absorbed in the time constant. Neither $y$ nor $u$ influences the result.

### Hitting the exact instruction count

The [executable program](tower.py) uses multiplier 2 for the source and 1 for the verifier. All registers except those explicitly initialized start at zero. The source initializes a tick of 3 and an elapsed count of 2 in two steps. It expands each subsequent selector and target-computation instruction into an increment by 3, a no-op and the original instruction, relocating jumps to the start of the triples. At the end the elapsed register equals the number $s\equiv2\pmod3$ of instructions already executed. The computed target $H=(n-1)^2+1$ also satisfies $H\equiv2\pmod3$.

Three instructions set $q=(H-s-3)/3$ by two subtractions and a division. The count is positive. The selector has fewer than $100(j+1)$ original steps on selected inputs, from the four-instruction shift loop and at most $j$ tower iterations of eight instructions each. Here $j\ge32768$. All source intermediates fit in $W^2$ values. Each iteration decrements $q$, branches to output if it is zero, then otherwise branches back. The last iteration saves one branch and printing 1 costs one step. The source halts at exactly $s+3+3q=H$.

For an in-memory source with the same threshold, replace the initial length instruction by copying the original length register, use equality branches against zero, and replace printing 1 by a no-op followed by `accept` under Lean's uncharged convention. Use just `accept` when the final instruction is charged. The no branch rejects. All other arithmetic used has the [corresponding instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L15-L47).

At $t_0=T-W+1$ and $t_1=T+1$ the time word is **1** in both runs. Only the later run should accept. In memory the observations argument makes this impossible with $c=1$, for every choice of $C,K$ and one verifier shared across the pair of deadlines. For every $C\ge1$ both certificate lengths exceed $W$, and the case $C=0$ also fails. Multiplier 2 suffices in either model by the same selector and a direct comparison to $H$. With $C=1$, both the full input and all times fit since $n+n^2+3<2^{2\lambda}$ for $n\ge2$. Thus the minimum raw multipliers are **1 for the library and 2 in memory** for these corresponding clock programs. The repaired interfaces both require 2.

This particular construction depends on the extra integer deadlines in Lean. [Another pair of programs](PowerOnly.md) separates the interfaces using only powers of two. There is no power of two in the late interval $(T,T+W+1]$. At power-of-two deadlines alone the selected source has no yes instances.

### Finite replay

Run `python3 -B tower.py` and compare [tower.log](tower.log). For $k=1$ it uses $j=32768$ and virtual inputs, so the actual enormous arrays need no allocation. It interprets both finite instruction lists, evaluating just the three-instruction delay loop by its exact count. The two decisive verifier runs both cost 131,143 instructions. The program checks 13 deadlines and verifies the interval bounds for all $W+1$ late deadlines at this size. The infinite-family proof above is mathematical, separate from the Lean repairs.

[Clock examples](Clocks.md) give a complementary family that forces full width even on power-of-two deadlines.
