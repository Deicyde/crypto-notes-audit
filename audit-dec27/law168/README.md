# Note 168 · What the exact oracle difference costs at the theorem's success threshold

**Recheck of [finding 97](../../v1-audit/168/README.md) and its [reverse simulation](../../v1-audit/168/Review.md).** The restricted example separates the costs of finding the sink at success $2/3$. At the actual threshold of [Theorem 1.3][main], **both oracles need zero queries on that example**. On the full independent construction, even the two-call quantum simulation suffices to transfer both leading exponents with the published schedules. A separate direct argument retains the finite constants too. I found no further specification error.

## First check the quantifiers

The [printed problem][main] and [formal problem][problem] allow an injective completely unimodal function with values below $4^n$. Each query returns its value and its outmap. A fixed reversal of binary wire order is free even for XOR queries, by permuting the answer register before and after the call. The minimum is the unique sink, since a global minimum has no decreasing edge and the whole cube is a face.

The [formal bounds][bounds] require existence of hard distributions in sufficiently large dimensions, with success **strictly greater than** $1/n$. [Theorem 1.3][values] follows for this problem using the [formal construction][proof] itself. There is no requirement that its values coincide with the paper's example, or that every restriction stay hard.

Indeed, for any uniform list of $2P$ instances the constant output equal to the first sink succeeds with probability at least $1/(2P)$, even with repetitions. For $P,h,L\ge1$ and $n\ge4Ph16^L$, this is at least $32/n$. In the example $P=35,h=L=1,n=2240$, the 70 distinct sinks give $1/70=32/n$. The [one-call obstruction](../../v1-audit/168/Review.md) on the full support concerns **exact implementation of the paper's XOR unitary**. It does not supply a lower bound for producing a correct sink at this threshold.

## On the full law

Use the [simultaneous coupling](../joint168/README.md) of all vertices, including the product with the [inactive suffix][product]. Draw uniform construction data, allowing different draws to give the same function. This is not a uniform draw over distinct functions. In the [script][script], heavy blocks enter the witness set early. The remaining writes of that phase are disjoint from them. On passing they leave the working set forever, and on descending the paper adds those same witnesses. These facts let both models use the same outmap. The coupling also needs fresh independent random data at every reached phase, as detailed in the earlier comparison.

For each address the [formal answer][reveal] has value $2^n\operatorname{position}(n,\sigma)+w$, where $w<2^n$ encodes the outmap. The [depth bound][depth] and [value construction][position] give $|\sigma|<n$. Recover the rank by division, then invert its recursion. The public sizes and test outcomes determine whether the next write is ordinary or terminal, or the run has halted. For each completed ordinary write with heavy flag $b$, emit $0,\neg b$. Emit just $0$ for a completed terminal write. Exhaustion of the list at a pending write gives refusal $1$. This recovers the [paper history][run]. Complement the emitted bits, pad on the right with zeros to $m=4Ph16^L$, append the $n$ outmap bits in paper order, and zero-extend the integer to $2n$ bits. Return the outmap separately too, as required by the [printed objective][objective]. Give any fixed default on invalid encodings.

There are two ways to use this decoder.

1. **Direct bound.** [Parameters.resists][reveal] allows any fixed function of address, history and outmap, provided the input map is valid and each solution has empty outmap. The printed objective has these properties by its injectivity and edge descent argument. The [resistance conclusion][hard] thus gives the original finite bound with fewer than $P^L$ rounds on this law. This application is a written instantiation. It costs no oracle conversion.
2. **Simulation using the formal objective alone.** Classically decode each query, tree by tree. [Worst-case caps][classical] must also hold outside the coupled inputs. Keep remaining query and round counters, stop before a batch would exceed either, and default on an incorrectly sized reply. Every promised within-budget trace survives, including ordered batches with repetitions or empty lists. Sequential queries can use singleton batches. A genuine list-map oracle always has the right reply length.

For the [fixed quantum rounds][quantum], put a blank answer scratch register beside each address and keep each original target in workspace. On the same active slots query into scratch, XOR the decoded value into the target, then query again to clear scratch. The middle map is an involution on **all** basis states, including invalid scratch. Correct decoding is needed only on actual replies. By linearity this implements the layer with arbitrary superpositions, targets and entangled workspace. Apply the old step on the original registers, leaving clean scratch untouched. The active sets remain predetermined, with $2q$ calls and $2R$ rounds for $q$ calls in $R$ rounds. The output law is identical pointwise on the coupled inputs.

## The factor of two fits both schedules

If $2R<P^L$, the resistance bound for [the specific formal law][reveal] gives success at most $(4q+1)^2\varepsilon$, with $\varepsilon=(L+1)n\exp(-h/4)$. Merely knowing the existence of some hard law would not justify this transfer. Take the [published schedules][schedules]

$$
Q=\lfloor n^{\log_2 n}\rfloor\quad\text{or}\quad Q=\lfloor 2^{n^\gamma}\rfloor,\qquad
h=\lceil4\ln(n^3(2Q+1)^2)\rceil,\quad
L=\left\lfloor\tfrac18\log_2(n/(4h))\right\rfloor,\quad P=16^L.
$$

Here $0<\gamma<1$ is fixed and $L\ge1$ eventually. For $q\le Q$,

$$
(4q+1)^2\varepsilon
\le \frac{(4q+1)^2(L+1)}{n^2(2Q+1)^2}
\le \frac{4(L+1)}{n^2}\le\frac1n,
$$

since $L+1\le16^L$ and $4Ph16^L\le n$. The [finite bound][finite] counts the actual queries, so $2q\le Q$ is unnecessary. Thus success above $1/n$ requires at least $P^L/2$ rounds under the cap. For sequential algorithms take one query per round, with the case of more than $Q$ queries immediate since $Q\ge P^L$ eventually. Halving subtracts one from $4L^2$ in the base-two exponent. The leading coefficients of $\log_2^2 n$ remain $1/16$ and $(1-\gamma)^2/16$. Simulation by itself loses the exact finite round cutoff.

The [formal asymptotic proof][scheduleLean] chooses other witnesses. For $n,Q\le2^g$, $h\ge36g$, the [earlier reserve check](../sink168/README.md) gives $(2Q+1)^2\varepsilon\le e^{-2g}/n\le1/n^3$, also enough for the factor four. This uses the witness estimates before weakening the bound to $1/n$.

## What was checked

[Queries.lean](Queries.lean) checks the copied rank recursion and decoder, basis permutations and layer identity under the pointwise decoder hypothesis, the uniform-list bound and the cleared integer inequality for the two-call margin. [Batches.lean](Batches.lean) checks caps and trace preservation for a standalone tree model. Neither file imports the upstream theorems. The coupling, concrete history translation, application of resistance, linear extension and real asymptotics above are written arguments.

Run `sh replay.sh /absolute/path/to/crypto-notes` from this folder with the [pinned checkout][pin], Python 3 and Lean 4.34.1 via elan. Omitting the path skips the upstream file and text comparison. The [finite check](check.py) enumerates short-list ranks through width 13 and checks the example and 336 integer margins. The script compares all 17 axiom reports with [expected.log](expected.log) and the finite results with [check.log](check.log). [verified.log](verified.log) records the combined output.

[pin]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L13-L39
[problem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L30-L87
[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L14-L36
[values]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L79-L80
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Main.lean#L22-L57
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L44-L48
[script]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction/Runs.lean#L172-L193
[reveal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L44-L67
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L20-L34
[position]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean#L167-L225
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L9-L57
[objective]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L62-L71
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds/Hardness.lean#L17-L27
[classical]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L96-L129
[quantum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L130-L158
[schedules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L50-L60
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L37-L44
[scheduleLean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds/Parameters.lean#L28-L108
