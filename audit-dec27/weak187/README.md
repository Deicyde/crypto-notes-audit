# Note 187 · Can one program meet all the triangle success bounds?

**Yes for every rational exponent in Theorem 3.1, even at exactly quadratic time.** This is a conditional equivalence. It supplies no new fast algorithm for random triangles without the solver premise.

The [printed theorem][paper] starts with constant success at time $n^{3-\varepsilon}$. The [formal theorem][main] allows a weaker hypothesis. Set $\theta=3-\varepsilon$ and use the [actual uniform triangle search][problem] with weights modulo $n^3$. In the time model [HasWeakSolver][weak] says that for **each** $\delta>0$ there exists a machine that eventually costs at most $n^{\theta+\delta}$ and succeeds with probability at least $n^{-\delta}$. The machine can change with $\delta$.

For every fixed rational $2\le\theta<3$, this is equivalent to the following condition in the same model.

> There is one finite randomized RAM that eventually halts within $\lfloor n^\theta\rfloor$ steps on every valid input and every tape. For every $\delta>0$ its success on the uniform graph is at least $n^{-\delta}$ for all sufficiently large $n$.

Only the success cutoff in the second sentence may need to change with $\delta$. The reverse implication is immediate. Below we prove the forward implication. It works by running a candidate on fewer vertices and exactly changing the modulus. Knowing which candidate is good or how quickly its estimates become valid is unnecessary.

At $\theta=2$, keeping **constant** success at the exact time bound would fail. The [adaptive reading estimate](Endpoint.md) gives success $O(1/\log n)$ even for expected quadratic input probes. This extends the endpoint check in [finding 99](../../FINDINGS.md) to graph search. It is consistent with the weaker success requirement. The [one-bit layout][cost] matters here. A packed simulation with a logarithmic overhead is within the exponent slack of the formal premise.

## How to reduce the number of vertices

Let $m$ be a power of two with $2\le m\le n/2$. Keep the first $m$ indices **in each part**. Write $Q=n^3$, $q=m^3$ and $r=\lfloor Q/(2q)\rfloor$. For each retained edge with original weight $X$, independently draw $U$ uniform in $[0,q)$. This uses exactly $\log_2 q$ fair bits. Residues below mean least nonnegative representatives.

* In two of the three part pairs, use $Y=X\bmod q$ if $X<rq$ and $Y=U$ otherwise.
* In the third pair compute $V=(-X)\bmod Q$. If $V<2rq$, use $Y=(-V)\bmod q$. Otherwise use $Y=(-U)\bmod q$.

These choices produce independent uniform small weights. More precisely, for the first rule write $X=aq+b$ when $X<rq$. Send $(X,U)$ to $(J,Y)=(aq+U,b)$ in that case and leave the pair unchanged otherwise. This is an involution. For the third rule negate the large input, use $2r$ whole blocks, and negate the small output. Both are bijections of $[0,Q)\times[0,q)$. **Conditional on the whole small graph and the solver coins**, the residual indices $J$ are still independent uniform values in $[0,Q)$. The solver sees only the small graph.

Suppose the answer is a small zero triangle with displayed weights $x,y,z$. Conditional on that graph and the solver coins, the choice of triangle can be completely adaptive. The first two residuals can each be any value below $rq$. They yield original weights $A,B<rq$ with those residues. Let $S=A+B<2rq\le Q$. For every $c<q$, the third residual
$$
J_3=q\lfloor S/q\rfloor+c
$$
yields original weight $-S\bmod Q$ because $S\bmod q=-z\bmod q$. All $(rq)^2q$ resulting residual triples are distinct. The same three vertices therefore work in the large graph with probability at least
$$
\frac{(rq)^2q}{Q^3}\ge\frac{q}{16Q},
$$
since $4rq\ge Q$. The proof includes $S=0$ and allows $q$ not to divide $Q$. The absence of a group quotient at most sizes is why simply reducing each entry modulo $q$ would be insufficient.

## One machine and one time bound

All logarithms in this construction are binary. Write $\theta=t/u$ with fixed positive integers $t,u$. On input size $n$, set
$$
L=\lfloor\log_2 n\rfloor,\qquad s=\lfloor\sqrt L\rfloor,\qquad
B=2^{\lfloor tL/u\rfloor-s}.
$$
Use a default answer at finitely many small sizes. Guess a dyadic exponent $d$ and a program, including its word-size factor, independently, each using $w=\lceil\log_2(L+1)\rceil$ bits. For programs use a fixed self-delimiting direct binary encoding and ignore trailing zero padding. Every particular finite program has probability at least $2^{-w}$ once its code fits. An out-of-range choice or malformed code returns the legal absent answer. Set $m=2^d$ and require $2\le m\le n/2$ and $m^2\le B$.

Construct the smaller [graph input][graph] by strided access to the original cells. Restore the size header $m$, all nine part-pair slots, the option tags, the six unused slots and the [binary residue widths][bits]. Run the guessed program on this input for at most $B$ simulated steps. Give it separate uniform coins and its [own word width][width]. Buffer output, check the [optional triple][problem] for format and range, re-encode at $n$, and return it only if the three original weights sum to zero modulo $Q$. Timeouts and failures return the absent answer. The algorithm can check the answer after the simulation without changing the conditional calculation.

The [RAM instruction set][ram] permits a fixed interpreter with polynomial overhead in $L$ per step. In detail, each field of a guessed program is at most $2^w=O(L)$, so simulated words have $O(L^2)$ bits. Scan the short program, store registers by name, and use a binary trie for the simulated memory, creating nodes only at written addresses. Implement arithmetic by bit operations with truncation, including the specified division by zero and shifts of at least the width. Draw a word from fresh fair bits. The interpreter needs at most $(B+1)\operatorname{poly}(L)$ cells, so its own fixed word factor can address all of them. The restriction, validation and simulation together take $O((B+1)\operatorname{poly}(L))$ actual steps on all tapes. Since $B\le n^\theta/2^s$ and $2^s$ dominates every polynomial in $L$, this fits the **exact** stated time eventually. These bounds do not depend on which code happens to be guessed.

## Why one fixed run distribution suffices

Fix any positive integer $i$ and put $k=8i$. Apply the assumed weak premise once at slack $1/k$, obtaining a fixed program. Consider its branch with
$$
b=\lfloor L/k\rfloor+1,\qquad d=L-b .
$$
These numbers are for the proof. The machine does not take $i$ as input. Eventually $b\ge s+1$, $d$ tends to infinity, and that fixed code fits. The chosen size is admissible because
$$
2d\le \theta d+d/k \le \theta d+b\le \lfloor \theta L\rfloor-s .
$$
Consequently the simulation always finishes on this branch at sufficiently large sizes. The branch has probability at least $2^{-2w}\ge2^{-2s}$. The small solver succeeds with probability at least $2^{-d/k}\ge2^{-b}$. Lifting loses a factor of at most $2^{3b+7}$ since $n<2^{L+1}$. Overall success is at least $2^{-(2s+4b+7)}$. For $b\ge8$ and $s\le b$,
$$
i(2s+4b+7)\le8i(b-1)\le L.
$$
This gives success at least $n^{-1/i}$. As $i$ was arbitrary, the same program meets every required bound.

## What the theorem needs

* For **real** $\varepsilon$ we can use a nearby rational saving without changing the final exponent in Theorem 3.1. For $(\alpha,D)=(0.321,21)$ or $(0.14,45)$ put $C=2+6/\alpha<D$. Choose rational $\xi$ with $C\varepsilon/D<\xi<\varepsilon$. A weak solver at exponent $3-\varepsilon$ is [also one][mono] at $3-\xi$. The result above applies there. The [general implication][general] at order $n^3$ gives the desired $\tau=3-\varepsilon/D$ since $\tau>3-\xi/C$. The [upstream proof][proof] uses the same strict room. The 21 case retains the thin-product hypothesis. No exact clock at an arbitrary noncomputable real exponent is inferred.
* For **circuits** the basic per-slack quantifier is easier to interpret. Choose a family for each $\delta=1/i$ and strictly increasing cutoffs after which both estimates hold. At each length use the last eligible family. This gives a single nonuniform family with $n^{\theta+o(1)}$ cost and at least $n^{-o(1)}$ success. At $\theta=2$ the [circuit wire convention][cost] precludes the sharper exact $n^2$ bound because it charges all input bits.
* The [APSP conclusion][apsp] asks for a correct **entire** distance matrix with probability at least $2/3$ on each graph without negative cycles. The argument here changes only the interpretation of the antecedent. It makes no claim that the oracle procedures of [finding 17](../../FINDINGS.md) have been extracted.

## Reproduction and limits

Run `sh replay.sh` with Lean 4.34.1 through elan and Python 3. [Sampler.lean](Sampler.lean) checks the two finite bijections. [Lift.lean](Lift.lean) checks the injection, the original modular equation for every packed triple and the probability arithmetic. [Schedule.lean](Schedule.lean) checks the integer exponent margins. [Triangle.lean](Triangle.lean) checks the finite ingredients in [the endpoint proof](Endpoint.md). Compare [24 reports](expected.log) with [the isolated run](verified.log).

[Python](check.py) counts every conditional lift for 5,782 small zero triangles, inverts the maps on 20,997 edge and pad pairs and checks 6,912 clock margins. See [the log](expected-python.log). Some small moduli illustrate the finite identities outside the theorem's family. These are standalone Std checks. The probability interpretation, asymptotic estimates, RAM interpreter and application to the original theorem are written arguments. No source project or compiled interpreter is claimed to have been verified by these files.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/tex/triangles.tex#L3-L7
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L55-L80
[weak]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L92-L105
[problem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L89-L100
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L52-L79
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L20-L29
[bits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L35-L51
[width]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L20-L47
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L16-L89
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Weakening.lean#L34-L44
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L149-L160
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Graphs.lean#L74-L111
[apsp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L39-L81
