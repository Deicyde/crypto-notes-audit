# Note 160 · One input length defeats every sufficiently small layout

**Theorem 10.3(b) survives a stronger test.** Fix the processor and its proposed time exponent. At arbitrarily large lengths, every way of fitting the input into memory with sufficiently short words fails on some closed quantified Boolean formula (QBF). All these layouts fail at the **same length**. They can fail on different formulas.

This sharpens the [QBF check for finding 73](../../note-160-layout/QBF.md). In [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L39) and [the formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L44-L54), the word width and the number of input bits packed into each cell can both be computed in linear time for part (b). The [original reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/LowerBound.lean#L127-L138) uses that assumption. The [earlier audit proof](../../note-160-layout/Thin.lean#L82-L96) removed both computation requirements for QBF. It still allowed the bad length to depend on the two choices. Part (a), the simulation for arbitrary languages, has a [different answer](../../note-160-layout/README.md) when the time limit for computing the packing is removed.

## What the two Lean results say

Fix a [uniform processor](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L113-L137) and a saving $0<ε<1/3$. A layout at length $n$ specifies a word width $u$ and a number $k$ of input bits per cell. The [fit conditions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L139-L158) are $1≤k≤u$ and $n≤k(2^u-1)$.

1. [Simultaneous layouts](Simultaneous.lean#L75-L106). There is a real $δ>0$, depending only on the processor and $ε$. For **every** time constant $C$ and cutoff $M$ in the natural numbers, there is a length $n≥M$ at which **every** fitting layout with $u≤n^δ$ gives a wrong answer for some promised input of length $n$ at some time
   $$t≥C\lceil n^{4/3-ε}\rceil+C.$$
   At the chosen length, $\lfloor\log_2 n\rfloor+1$ fits under the width cap for $n≥1$. Taking one input bit per cell already works for that width. The set of layouts is nonempty.
2. [Simultaneous packings](Simultaneous.lean#L111-L124). Fix any width schedule that eventually lies below every positive power of $n$, and assume some packing fits it at each length. At arbitrarily large lengths **every** fitting packing for that width fails. This follows by taking the cutoff beyond the point where the width stays below $n^δ$.

The [answer convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L145-L158) requires the low bit to be correct from the deadline onward. A single later error suffices. The proof allows the time of the error to depend on the layout. It gives no error frequency and no guarantee of a mistake at the exact deadline.

The inputs all belong to [one family of padded closed formulas](../../note-160-layout/Thin.lean#L15-L17). At each such length they [share a prefix](../../note-160-layout/PaddedFormat.lean#L36-L45) leaving only $O(n/\log n)$ bits free. There is no promise on the processor’s behavior outside that family.

## Why the same length works

First fix one deadline, $\lceil n^{4/3-ε/2}\rceil+1$. Suppose that for every $δ>0$, all sufficiently large lengths have *some* fitting layout of width at most $n^δ$ that works on the entire promised family from this deadline onward.

Using $δ=1$ gives a starting cutoff. At every length beyond it, [choose the smallest width of any successful layout](Simultaneous.lean#L26-L58) and a successful packing at that width. Use any fitting layout at earlier lengths. For every $δ>0$ the chosen widths are eventually at most $n^δ$, because a successful candidate at that bound eventually exists. The choice need not be computable. This is precisely why the previous proof for [arbitrary length-dependent schedules](../../note-160-layout/DomainStage.lean#L98-L129) matters. Applied with saving $ε/2$, it forces an error beyond the starting cutoff, a contradiction.

This gives one exponent $δ$ before we choose $C$. The [fixed deadline](Simultaneous.lean#L62-L70) eventually exceeds $C\lceil n^{4/3-ε}\rceil+C$ for every fixed $C$. Increasing the cutoff therefore proves the claimed order of choices.

## A short list of tests suffices, but one can fail

The next two consequences are written arguments.

**A small list.** For any $γ>0$, repeat the result with a rational positive saving smaller than $ε$, and choose a rational $0<d<\min(δ,γ/2)$ for the resulting exponent. There are at most $\lfloor n^d\rfloor^2<n^γ$ layouts with $u≤n^d$ for $n>1$. At a common bad length, take one witness per fitting layout under that cap. This gives fewer than $n^γ$ test formulas covering them all, with a possibly different error time for each.

For a fixed processor and these rational constants, one can even search for such lists. Enumerate lengths beyond the cutoff with at least one fitting layout, and enumerate [padded formulas](../../note-160-layout/PaddedFormat.lean#L14-L24) and times in parallel. The caps and deadlines use rational powers and admit integer comparisons. A finite closed formula can be evaluated directly. The uniformity witness computes the processor maps, so each finite run can be checked. Record a length as soon as all of its finitely many layouts have witnesses. Raising the cutoff after each success gives an increasing sequence. The proof supplies neither an algorithm for selecting $d$ from a processor nor a bound on the search time.

**One formula need not suffice.** The [earlier uniform processor](../../note-160-layout/Processor.lean#L18-L54) starts in state $k$ and leaves it unchanged. At any selected length $n≥2$, take $u=\lfloor\log_2 n\rfloor+1$. Both $k=1$ and $k=2$ fit, since $u≥2$ and $n<2^u$. Their answers are permanently true and permanently false, respectively. On each individual formula one of them is right at every time. Thus no single formula can defeat both. This argument simply compares the two layouts. It gives no solver allowed to pick a packing from the formula’s truth value.

## Reproduction and scope

Set `SOURCE` and `AUDIT` to absolute paths to the pinned source and this audit.

```sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build SizeDepth.RAM.Textbook SizeDepth.RAM.Speedup
lake env sh "$AUDIT/audit-dec27/width160/replay.sh" "$SOURCE"
```

The [runner](replay.sh) builds the nine [earlier audit files](../../note-160-layout/README.md#reproduction) needed by `Thin` and compares their 43 axiom reports against the corresponding sections of the [existing log](../../note-160-layout/expected.log). It then checks [Simultaneous.lean](Simultaneous.lean) against [two additional reports](expected.log). These use the original general RAM. The results here do not establish the analogous simultaneous claim for the separate fixed-program word RAM.

For this recheck we compiled the new file against the previously checked dependency build and compared the two new reports. We verified the earlier log selection and the runner syntax separately. We did not rebuild the full dependency chain a second time.
