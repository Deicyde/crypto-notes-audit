# Note 147 · Does the subcube theorem prove the parity bound as stated?

**Yes.** We checked two possible gaps. The [paper][choice] picks candidate bits before it picks the input. The [formal proof][candidate] makes the choices in the opposite order. And the [parity proof][layers] needs a result inside a partly fixed cube, while [Theorem 1.2][statement] speaks only about a full cube with numbered coordinates. Neither difference costs the conclusion.

In [Lean](Bridge.lean) we proved the direct implication `CommonSubcube → ParityLowerBound` and checked two ways to discharge its premise. In one we use the published Theorem 1.2. In the other we construct **one set of free bits that works around every input passing the margin checks**. The latter set of inputs has probability at least **31/32** under the proof's weighted distribution. This need not be its fraction of all Boolean inputs.

## One set can be chosen in advance

A gate's margin at an input is the absolute distance of its weighted sum from its threshold. We use [strict representations][strict] so the distance is positive. Flipping a bit can consume at most its absolute weight divided by the margin, called its share.

Fix any allocation maximizing the paper's objective. A dial is a gate together with a batch size and a power. For each dial that bought no bits, count the unsold bits whose share reaches $40/u$, where $u$ is that dial's power. An input passes if each count is strictly smaller than the corresponding batch size.

1. The [single-dial bounds][off] and [sum estimate][numbers] imply that the probability of failing at least one test is at most $1/32$. The original proof only needs this probability to be below one. See `audit_mass`.
2. For **each gate separately**, take a passing input where its margin is least. Every share of that gate is then largest. Run the [removal argument][remove] there. Take the union of the removed bits over the gates and discard the sold bits too. The count leaves at least $13n/25$ candidates. For every passing input the individual and total shares on these same candidates meet the required bounds. This argument permits different minimizing inputs for different gates.
3. The [selection lemma][selection] states the cardinality and share bounds. Its conclusion does not explicitly require the selected bits to be candidates. In `audit_anchors` we assign share one outside the candidate set, leaving every hypothesis on the set unchanged. As there is at least one gate, a sum strictly below one excludes every outside bit. Taking worst shares again gives a single choice valid at every eligible input.
4. In `audit_uniform` we combine these steps. The same $k$ coordinates can vary around **any** passing input. Each gate keeps its value on the resulting subcube. Its value may differ between two such subcubes. Choosing just one passing input gives `audit_subcube`, exactly the original proposition.

We tested [why unsold bits matter](Allocate.md), [an equality case with different minimizing inputs](Margins.md) and [the two sampling laws](Sample.md). The last check gives a separate deterministic argument for selecting bits. The Lean proof above still uses the upstream sampling lemma.

## From the public statement to a circuit

The new implication [starts with numbered coordinates](Bridge.lean#L15-L49). For a layer, first substitute the constant values of earlier gates. Restrict the resulting threshold functions to the currently free coordinates. Number those coordinates and the gates with two bijections, apply the theorem once to the whole layer, and map back. We checked containment in the old cube and simultaneous constancy on the new cube.

The [layer induction](Bridge.lean#L52-L84) lets an empty layer keep the same dimension. For a nonempty layer of width $w$, the argument needs $10^5 w k$ available coordinates to leave $k$ free. Whenever this step fits, $32w\le n$. Also $w\le s$ for a size budget $s$. For $n\ge3$ and $s\ge1$ we can therefore use the following final dimension, rounding only after squaring. Here $e=d-1$ and logarithms are base two.

$$
K=\max\{2,\lceil(\log_2\min\{n,32s\})^2\rceil\}.
$$

A final threshold cannot agree with parity on two free coordinates. Using that [last-layer fact][square] and the [formal product estimate][average], `audit_bound` yields

$$
s>\frac{e}{10^5}\left(\frac{n}{K}\right)^{1/e}
\qquad(e\ge1,\ 3e\le10^5s).
$$

The size condition matters when depth is only capped. For [exact path depth][depth], the path itself supplies at least $d$ gates. Taking the paper's larger $K=\lceil\log_2 n\rceil^2$ for $n\ge3$ gives the [stated bound][lower] directly. This does not extend it to arbitrary depth caps without a size condition. See the [previous depth check](README.md).

For an integer boundary check, take depth two, $s=2^{20}$ and $n=10^5s\cdot25^2=65{,}536{,}000{,}000{,}000$. Since $32s=2^{25}$, the smaller choice gives $K=625$. A circuit with at most $s$ gates would require $s>s$. The original numerical bound alone gives at least 309,717 gates here, since $2^{45}<n<2^{46}$. The example tests the strict inequality in our deduction. It makes no claim about the optimal size.

## What was checked

[The extractor](parity.py) reads all 53 pinned module bodies needed for `ParityThreshold.Parity`, including 16 from Note 147. It replaces their import lines with a single Mathlib import and scopes each body separately. We compiled this combined module and imported it for our proofs. We did not rebuild every original module boundary or every note in the repository.

The [transcript](Bridge.log) checks the presence or absence of 35 named dependencies for each of four roots, following definition and proof bodies within the two modules. It also records 19 axiom reports. The original and our combined proof share 18 of the checked steps, including the rotation estimate, the allocation inequalities, sampling without replacement, the path conversion and the last-layer obstruction. The combined proof bypasses nine other steps, including the original candidate construction, restriction to subcubes and product-of-widths proof. This is a second derivation of those steps with common inputs. Some numerical estimates and counting arguments adapt the pinned proofs directly.

Run `sh replay.sh /path/to/crypto-notes` with Lean 4.34.1 and an absolute `LEAN_PATH` for the pinned Mathlib dependencies. The [script](replay.sh) compares the Lean and three Python transcripts. We first used cached imports, then reran the full script with normal imports and matched all four transcripts byte for byte. The numerical depth-two example above is written arithmetic.

[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/proof.tex#L109-L127
[candidate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Candidates.lean#L95-L126
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/parity.tex#L11-L21
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L42-L47
[strict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Margins.lean#L42-L67
[off]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Allocation.lean#L210-L229
[numbers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Parameters.lean#L124-L151
[remove]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Candidates.lean#L22-L48
[selection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/FreeBits.lean#L16-L41
[square]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Layers.lean#L132-L153
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity.lean#L18-L29
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Depth.lean#L16-L47
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L20-L25
