# Note 147 · When can parity use the fewest gates?

**Theorems 1.1 and 1.2 survive.** The [previous review](../../circuit-inputs/Depth.md) showed why replacing the actual depth by an arbitrary upper bound can fail. We checked the precise range of that failure, including the paper's [999-bit example][intro]. At depth four, 22 gates suffice in place of the illustrated 28. We prove optimality of 22 under a restriction on the input signs. For unrestricted weights our finite lower bound is 12. At unrestricted depth the exact answer is ten, and every ten-gate solution needs depth ten.

## Two gates have a sharp common subcube bound

A unate function is monotone after possibly complementing some input variables. Call the value toward which each coordinate increases the function its preferred value. A threshold function is unate by the signs of its coefficients. Combine repeated wires before choosing signs, and assign either sign to zero coefficients. Different gates may prefer different values.

One such function on at least $2k$ variables is constant on a subcube with $k$ free bits. Put $k$ bits at their preferred values and all others at the opposite values. If the result is one, keep the first group fixed. Otherwise keep the second group fixed.

**Two unate functions on at least $3k$ variables are simultaneously constant on a subcube with at least $k$ free bits.** If either is constant with $2k$ bits free, apply the preceding argument to the other on that subcube. Otherwise, for each function fixing any $2k$ preferred values forces one. Indeed, a counterexample could only stay zero upon changing those $2k$ bits away from their preferred values. This would leave a forbidden constant subcube. The dual statement holds for fixing $2k$ opposite values.

At the first function's preferred input, mark all coordinates that favor the second function if its answer is one, or oppose it if its answer is zero. Keeping every marked coordinate fixed preserves the second answer by monotonicity. If at most $2k$ are marked, extend them to $2k$ coordinates. If more are marked, take any $2k$ of them by the forcing property. Either way both answers are fixed.

Consequently the exact worst-case guarantee for two threshold functions on $N$ bits is $\lfloor N/3\rfloor$. Cut the $N+1$ possible counts into three consecutive intervals as equally as possible and use thresholds at the two boundaries. Any constant subcube of dimension $t$ realizes $t+1$ consecutive counts inside one interval. This agrees with [Lean's upper obstruction][optimal]. The argument removes the size conditions of [Theorem 1.2][subcube] for two gates only.

## Exact size and the depth qualification

For parity on $n\ge2$ inputs, the output must come from a gate in the [formal model][circuit]. Freeze gates in topological order, always working within the current subcube. A single gate costs at most a factor of two in dimension, rounding down. Two gates in the same layer cost at most a factor of three together because earlier gates are already constant. Restrictions preserve unateness in the remaining input bits. If any free bit is left at the end, parity still changes and the output cannot be constant.

Thus $s$ gates require $n<2^s$. With $p$ disjoint pairs formed within layers, the stronger constraint is

$$
n < 3^p 2^{s-2p}.
$$

Before counting layers discard unused gates and absorb input-independent wires, as in the [paper][digits] and [path comparison][paths]. For depth at most $d$ and $s\ge d$, at least $\lceil(s-d)/2\rceil$ pairs can be formed, since at most one gate per layer is unpaired. More pairs decrease the right side. The bound also applies to size budgets by padding with unused gates at existing levels.

Let $L=\lceil\log_2(n+1)\rceil$. The minimum gate count is **exactly $L$** without a depth cap. Read the binary digits of the count from high to low, subtracting earlier digits with their place values before the next threshold. The low bit is already the output. This saves the last identity gate of the [general construction][formalcount] at base two. For every $d\ge L$ the minimum at depth at most $d$ is $L$, and at exact depth $d$ it is $d$ by appending copies.

At cap $s-1$ with $s\ge3$, the largest input length attainable with $s$ gates is exactly $3\cdot2^{s-2}-1$. The pair bound gives necessity. For sufficiency start with a ternary digit using two simultaneous thresholds, then read $s-2$ binary digits. This also shows why 999 inputs require the full ten levels at size ten. Nine levels allow at most 767 inputs.

For $n\ge3$, let $H=\lceil\log_2 n\rceil$ and $e=d-1$. The [numerical theorem][main] is for **actual depth**. Its attempted extension to every circuit of depth at most $d$ fails **exactly** when

$$
d\ge L \quad\text{and}\quad n e^e\ge H^2(10^5 L)^e.
$$

Below $L$, every circuit has at least $d$ gates, so [the formal helper][helper] applies. At and above $L$, substitute the attained minimum into the strict lower bound. For 999 bits the first failing cap is 999,999. Indeed $R=n/H^2=9.99$ and $eR^{1/e}$ increases for $e>\ln R$. At $e=10^6-2$, $(10^6/e)^e<\exp(2)<R$. At $e=10^6-3$ its logarithm exceeds $3e/10^6>2.9>\ln R$. No such substitution is made in the paper.

## The 999-bit circuit at depth four

Use radices $8,8,8,2$ with place values $128,16,2,1$. For a radix $b$ at place $r$, compare the residual count to $r,2r,\ldots,(b-1)r$ in parallel. Subtract $r$ times the number of successful comparisons in later layers. This costs $7+7+7+1=22$ gates and covers counts through 1023. All primary coefficients are one. The sum of absolute input and previous-gate coefficients is at most $999+1022=2021$ per gate. [Small weights][weights] count the absolute sum, excluding the threshold.

Suppose one common choice of input complements makes each gate's direct input coefficients either all nonnegative or all nonpositive. Coefficients of earlier gates are unrestricted. Walk from all zeros to all ones in the complemented coordinates, changing one coordinate per step. Parity alternates. On a stretch where all earlier layers are fixed, every gate in the next layer changes at most once. A layer of width $w$ divides each stretch into at most $w+1$ pieces. The output splits each remaining stretch into at most two pieces. With 21 gates the other three layers have total width at most 20, giving at most $2\cdot7\cdot8\cdot8=896$ pieces by balancing the three factors. We need 1,000. This proves the restricted optimum. Without the sign restriction, eleven gates at depth four give at least four pairs, hence at most 647 input bits. The unrestricted interval is **12 through 22**.

## What equality forces at 2ˢ − 1 bits

For $s\ge2$ and $n=2^s-1$, every optimal circuit computes the successive count digits up to a common complementation of selected inputs and separate output polarities at the gates. Here is an induction for parity or its complement with a designated gate output, including the one-variable base case.

Orient the inputs to make the first gate monotone. Put $m=(n-1)/2$. The first gate must be majority. If it were true with at most $m$ ones, fixing those ones would leave at least $m+1$ free bits for $s-1$ gates, impossible. The same argument applies to a false answer with at most $m$ zeros. On any $m$ free inputs with the rest fixed all zero or all one, the first gate is fixed and the remaining circuit attains equality again.

The second gate on each such restriction is a signed majority on the free coordinates. Its signs are those of its direct coefficients, which must all be nonzero since each free input matters. They must agree across coordinates. Otherwise compare two free sets that share $m-1$ coordinates and interchange a positive and negative coordinate. Set the common coordinates to match exactly half of their preferred values and the rest of the input to zero. The two signed majorities would give different answers on that same input.

By induction the later gates on each restriction give the remaining binary digits of the free count up to output polarity. Complementing all free inputs replaces the count $z$ by $m-z$ and complements all those digits. Fixing the other $m+1$ inputs to ones adds a power of two and leaves the lower digits intact. Each gate's polarity agrees across the restrictions. For a digit of place $r$, increase a free count from $r-1$ to $r$ by flipping any chosen free coordinate. All earlier gates are unchanged. The sign of that direct coefficient therefore determines the polarity. Every pair of coordinates can be free together when $m\ge3$, and the case $m=1$ was already settled by the second-gate argument. These subcubes cover every input.

There is also a sharp integer weight test after normalizing the polarities. Each primary coefficient is at least one. To isolate an earlier digit of place $h>r$, compare nested input sets of weights $r$ and $h+r-1$. Among prior digits only $h$ changes, from zero to one. The current digit drops from one to zero despite $h-1$ added inputs. Its coefficient on the earlier gate is therefore at most $-h$. The minimum absolute weight sum at place $r$ is $n+2^s-2r$, attained by subtraction. Normalizing polarities preserves absolute coefficients after collecting repetitions. Splitting a coefficient across wires cannot reduce their absolute sum.

## Replay and scope

[Freeze.lean](Freeze.lean) proves the one- and two-function subcube bounds under the Boolean definition of unateness. It works with a list of distinct variables. In the pair lemma the base point is existential. To preserve prescribed values outside the list, first restrict the two functions by substituting those constants. This preserves unateness, and the returned free coordinates are all on the list. Run `lean -j1 -DautoImplicit=false Freeze.lean` under Lean 4.34.1 and compare [the axiom reports](freeze.log). [The checker](count.py) tests all ordered pairs of unate truth tables on three and four bits, the mixed-radix construction, the sign consistency test at three and seven bits and the integer comparisons through 4,095 bits. Run `python3 -B count.py` and compare [the output](count.log). The circuit translations, cutoff and classification are written arguments. This check does not rebuild Lean or establish optimality of 22 gates for arbitrary signs.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L7-L14
[optimal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Optimal.lean#L25-L36
[subcube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L24-L30
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L17-L29
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/parity.tex#L3-L9
[paths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Depth.lean#L32-L60
[formalcount]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Counting.lean#L59-L99
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L20-L34
[helper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity.lean#L32-L54
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Definitions.lean#L30-L33
