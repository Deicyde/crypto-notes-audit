# Note 165 · The two verifier interfaces can each have a width advantage

Restricting the deadlines to powers of two still permits a width difference if argument fit is omitted. In one example the separate-array verifier can recover a lost bit of information about the deadline from the array length. In the other, adding the header hides a decisive word of the original input. **Neither interface always needs the smaller multiplier.**

These are minimum values of $c$ in a verifier word of $c\lambda$ bits, with $d=2$. Each cell gives the pair **(separate array, in memory)**.

| Corresponding source programs | Powers of two, no fit condition | All integers, no fit condition | Arguments must fit, either deadline domain |
|---|---|---|---|
| Clock selected by length | (1, 2) | (2, 2) | (2, 2) |
| Odd last word at lengths at least 16 | (2, 1) | (2, 1) | (2, 2) |

In each row there is **one fixed source per interface**. Their instruction lists differ. They have the same acceptance predicate on all admissible inputs and deadlines. A verifier, its multiplier and its constants must be fixed for that source and work for every input and deadline in the column. The lower bounds compare two cases with the *same* verifier. If it could be chosen separately for each input and deadline, it could simply hardcode that answer.

The [actual Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L64) use the middle column. The first column is a diagnostic variant. The [paper's deadlines](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L34) are powers of two and its [in-memory model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L5-L25) requires the arguments to fit. The fit column requires $t<2^{c\lambda}$ and enough addresses for the supplied data, including a representable total length for the separate array. It imposes no extra scratch-space margin. Neither speedup theorem minimizes $c$, and the time-class equivalence makes no such assertion. The examples do not contradict any of these theorems.

## What a verifier sees

The [original input](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L22-L43) has $n\ge2$ words, each less than $n$. Its [scale and word length](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L25-L39) give $\lambda=\lfloor\log_2 n\rfloor+1$. The library verifier uses this original scale even when run on $[n,t]$ followed by $x,y,[u]$. The [input and length instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L68-L89) see only the first $W=2^{c\lambda}$ positions and the length modulo $W$. The [in-memory verifier](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L83-L97) instead receives $n,t,u$ in registers and $x,y$ in memory. Write $m=\lceil Ct/\log^*t\rceil$ for the certificate length.

Here is the collision test used below. At fixed $x$, suppose two deadlines agree modulo $W$ and both certificate lengths are at least $W$. For in-memory verification the answers must agree. For the library the same conclusion holds if the two lengths also agree modulo $W$. Copy just the visible certificate prefix and fill any remaining positions with zeros. This choice works for every $u$ simultaneously. Match the test names in the in-memory registers. The library cannot reach the last word. Each paired run is indistinguishable at every step. Even if the allowed times $Km$ differ, the verdict is already required by the earlier budget and persists. Apply the same argument in both directions to transfer the existential, universal verdict. For $C=0$ both certificates are empty and matching $u$ directly suffices.

## A clock with just one late power of two

Let $T_0=1$, $T_{i+1}=2^{T_i}$. Select the lengths given by

$$
L+1=3\cdot2^k,\quad k\ge1,\qquad
j=T_{L-1}/2,\qquad n=3\cdot2^{j-1},\qquad T=T_L=2^{2j}.
$$

The first case has $k=1$, $L=5$, $j=32768$. Since $2^j<n<2^{j+1}$, the precise width parameter is $\lambda=j+1$. For $c=1$, $W=2^{j+1}$. We have $T_{L-1}=2j<n<T$ and $n^2=9T/4$. Hence $\log^* n=L$, and the legal powers are $W,2W,\ldots,T,2T$. Only $2T$ exceeds $T$.

The source rejects unselected lengths. At selected lengths it first accepts at $H=T+1$, independently of the data. The fixed implementation is described below.

**Library upper bound for powers.** Use $c=C=1$. Reject unselected lengths. On selected lengths subtract $n+3$ from the length instruction modulo $W$ to recover $m\bmod W$. Accept precisely when

$$
R=(Lm)\bmod W\ \ge L.
$$

This verifier never reads the time cell. Every admissible power is a multiple of $W$. Through $T$ the log-star value is $L$, so $0\le Lm-t<L$ and the verifier rejects. At $2T$ put $\ell=L+1$ and $e=\ell m-2T\in[0,L]$. Since

$$
\frac{2T}{W\ell}=\frac{2^{j-k}}3,
$$

its fractional part is $1/3$ or $2/3$. Rounding up to obtain $m$ gives $W/3\le m\bmod W\le2W/3+1$. There is no wrap in this interval. As $W/3-1>L$ already at the first case and thereafter ($j\ge L\ge5$), $R=(e-m)\bmod W\ge W/3-1>L$. Thus the verifier accepts the last power. Multiplication, subtraction, division by $L$ and a zero test suffice for this rule.

**Memory lower bound for powers.** At $T$ and $2T$ the time words coincide. For $C\ge1$ both certificates exceed $W$ since $T/W=2^{j-1}>L+1$. The collision test applies for every $C$, including zero, but only the later deadline is a yes instance. This obstruction already holds for the single length at $k=1$.

**An all-integer lower bound for both interfaces.** Use the same source and compare

$$
a=WL,\qquad b=W(L+1)\left(\left\lfloor\frac{T}{W(L+1)}\right\rfloor+1\right).
$$

We have $n\le a\le T<b\le T+W(L+1)\le n^2$. The log-star values at $a,b$ are respectively $L,L+1$ since $n^2<2^T$. Both time words vanish and the certificate lengths are multiples of $W$, each at least $W$ for $C\ge1$. The same collision now applies even to the library. This explains why restricting the allowed deadlines can lower its minimum.

### Implementation and time bounds

The [instruction lists and interpreter](power_only.py) use the [library operations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L11-L52) and [in-memory operations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L14-L47). A zero test in memory compares to a dedicated zero register. The source uses multiplier two.

* Reject $n<16$ using the quotient by 16. At widths where 16 wraps to zero, division by zero gives zero too. Check divisibility by three by division and multiplication. Compute $p=2\lfloor n/3\rfloor$ and check that it is a power of two by $p\mathbin{\&}(p-1)=0$. Count right shifts to recover $j=\log_2 p$. Iterate $r\mapsto 2^r$ by left-shifting 1, starting at 1. Stop at equality with $2j$, rejecting an overshoot or a zero shift result. Shift overflow implies an overshoot since $2j$ fits. After $h$ successful iterations test that $h+2$ is three times a power of two of exponent at least one. This gives exactly the selected lengths, with $L=h+1$.
* For exact source timing, set a tick to 3 and an elapsed register to 2 in two instructions. Replace each selector instruction and each instruction computing $H=p^2+1$ by a triple consisting of adding the tick to elapsed, a no-op and that instruction. Relocate jumps to the triples. Obtain $n$ by an input-length instruction or by copying its initial register. At the end, elapsed equals the step count $s\equiv2\pmod3$. On selected inputs $H=2^{2j}+1\equiv2\pmod3$. Before tripling there are fewer than $100(j+1)$ instructions executed, by the four-step shift loop and at most $j$ tower rounds of eight instructions. Since $j\ge32768$, $H>s+3$. These values fit in $2\lambda$ bits.
* Two subtractions and a division set $q=(H-s-3)/3$. Decrement, branch to success on zero, otherwise branch back. This costs $3q-1$ steps. Printing 1 and falling off the end costs one more. Use a no-op followed by the free accepting instruction under Lean's in-memory convention, or a charged accept under the paper's convention. First acceptance is exactly $s+3+3q=H$.
* At multiplier two a verifier in either interface runs the selector and directly tests $T<t$. For $C=1$, $1\le m\le t$, so all arguments fit because $n+n^2+3<2^{2\lambda}$ (check $n=2$ directly and use $(n+1)^2$ thereafter). Every selector takes $O(\log n)$ steps. This is $O(m)$ uniformly since $t\ge n$ and $\log^*t\le 1+\log_2 t$. A single sufficiently large $K$ covers small lengths too. Requiring fit rules out multiplier one even just at time $T$.

## The opposite direction, with no clock

For the second row the source accepts if $n\ge16$ and the last input word is odd. Use the same quotient guard, read position $n-1$ and test the low bit by AND with 1. The sources use multiplier one. All yes instances accept within 12 steps, hence by every allowed deadline. Other inputs never accept.

The in-memory verifier repeats that test with $c=C=1$, ignoring $t,y,u$. It sees the original final word. In contrast, for $n=2^j-1\ge31$ and $t=2^j$ the narrow library has $W=n+1$ addresses. The last input word lies at **index $2+n-1=W$**. Two inputs differing just there, with values 0 and 1, give identical visible data and identical total lengths for the same certificate and test. All runs have the same budget. No verifier of this width can distinguish them, even at that one deadline.

The wider library verifier reads the word at $n+1$. The preceding fit calculation works in both models. With a fit requirement, $t=W$ itself rules out the narrow multiplier for both. These facts prove the second row in either deadline domain.

## Reproduction

Run `python3 -B power_only.py` and compare [power_only.log](power_only.log). The program checks the selectors through length 4096. At the first selected length it uses virtual input arrays, accelerates only the explicitly counted delay loop, checks the three source thresholds and both decisive narrow verifier executions, and checks the residue test at all 32,769 power-of-two deadlines. It checks the wide verifiers at seven integer deadlines. The reverse example tests every last entry for lengths 2 through 64 and the concrete missing-word collision at length 31. The universal lower bounds and infinite-family arguments are written proofs. These finite tests are independent of the Lean proof checks.
