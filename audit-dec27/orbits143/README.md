# Note 143 · The full cut gives a partition of inputs

**The $5.23n$ gate bound survives an extractor test on fewer pairs of sets.** For [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/tex/intro.tex#L4-L10), it suffices to test pairs $A,B$ on which every sum has a unique representation. The entropy threshold $E=n/10^9$, error term $2^{-\sqrt n}$, gate count and starting length stay the same. This restriction is strictly weaker, even at the original lengths and with error $2/n$.

This is a robustness result. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/tex/decompositions.tex#L6-L21) and [formal definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Definitions.lean#L34-L59) agree on independent uniform choices from $A$ and $B$. They require uniform coverage after averaging. [Finding 35](../../theorem-examples/README.md#note-143--an-even-cover-need-not-be-a-partition) distinguishes that condition from a disjoint partition into rectangles. The [earlier follow-up](../../v1-audit/143/README.md) recovered such a partition for the plain cut using knowledge of the opposite coordinates. The full cut allows overlapping regions. We recover a partition into sumsets without that knowledge. These sumsets need not be rectangles in the original coordinates.

## What the original construction already guarantees

For a pair of shares $p=(a,b)$ let $C_p=A_p\times B_p$ be its [product of alternatives](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L90-L117) and let $S_p$ be the set of distinct sums of pairs in $C_p$. Two facts suffice.

* The products partition **pairs**. The [circuit identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Conversation.lean#L46-L60) provides the required view equations. The [full construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/ReadOnce.lean#L177-L193) invokes this identity with the exposed wires and the switches.
* For every binary vector $c$, shifting both shares by $c$ sends $C_p$ onto $C_{p+(c,c)}$. Each test uses one share from each pair, so the two copies of $c$ cancel. This shift fixes all sums and both side sizes.

If $S_p$ and $S_q$ meet, pick a representation of the common sum in each product. The unique simultaneous shift carrying one representation to the other sends the whole first product to the second because products partition pairs. Thus the two images are equal. Every input occurs, for instance as itself plus zero. The distinct images partition **inputs**, and each is monochromatic by the [output condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L138-L149).

Fix a product $A\times B$. Let $H$ be the shifts that preserve it. This is a binary vector subspace, and each side is a union of $H$-cosets. Starting from any representation of a given sum, the simultaneous shifts in $H$ list all its representations exactly once. A shift taking one pair of the product to another preserves the entire product. Thus every sum has the **same multiplicity** $|H|$, and sampling from the product is uniform on the distinct sums in that cell. Sampling the cell of a uniform pair gives each cell its fraction of the input cube by the [uniform sum law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L117-L133). Side sizes are constant across translated copies of the product.

These conclusions apply directly to the original construction. They already suffice if one wants balance under the uniform distribution on distinct sums for every large pair. The extra step below permits the test to omit all pairs with repeated sums.

## Removing repeated representations

Let $r=\lceil E\rceil$. Choose complementary subspaces $U,V$ of $H$ by dividing a basis as evenly as possible. In each $H$-coset choose one representative. In $A$ retain that representative plus all elements of $U$. In $B$ use $V$ instead.

Every sum still occurs. For a given pair, write the left offset from its representative as $u_1+v_1$ and the right offset as $u_2+v_2$. Shift both by $v_1+u_2$. The new left offset lies in $U$, the new right offset in $V$. Two retained representations of the same sum would differ by a common shift in $H$, hence in both $U$ and $V$, forcing the shift to be zero.

If the original sizes are at least $2^{2r}$, both retained sizes are at least $2^r$. Indeed if $\dim H≥2r$ each selected subspace already has that size. Otherwise at most $r$ dimensions are discarded on either side. The [bottleneck branch](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Kernel.lean#L17-L34) needs no such extra room. Its [disjoint coordinate sets](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Conversation.lean#L92-L103) already give unique representations after shifting.

## Checking the extra room in Theorem 5.2

Here we change a cutoff inside the proof. The published [full cut](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/FullCut.lean#L83-L100) only promises $E$ bits per side. Keep the original bottleneck test, modified gates, cuts and codes. In the remaining branch [list the switched-off inputs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/ReadOnce.lean#L22-L40) when their count is **less than $2r$**, and otherwise list none. Mask the listed inputs as before. We check both places where the cutoff matters.

1. **Probability of a poor saving.** The [subcube argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/ReadOnce.lean#L76-L119) still applies. The switched-off set is unchanged by masking, and the number of preimages is at most $2^{2r}$. The [uniform failure bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/Saving.lean#L155-L169) is $e^{-3E}$. The new product is at most $e^{-E}$ because $2r\ln 2≤2E$ for $E≥4$, using $\ln 2<3/4$. This is precisely enough at the [only use of the density bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/FullCut.lean#L58-L78). The other two cases allow any modified input law.
2. **Number of small parts.** With at least $2r$ switches off, each view leaves an entire subcube of that dimension. Otherwise its label consists of the list and a modified view, by [the same wire identities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/ReadOnce.lean#L121-L175). A list with at most $2r-1$ elements splits into three lists of at most $r-1<E$ elements. The [subset bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Background/Subcubes.lean#L25-L34) therefore costs at most $300E$ bits in total. On the [good set](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/GoodRegions.lean#L39-L42), the modified view costs at most $n-1000E+1$ more. The [small-part count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L75-L87) bounds the probability of a part smaller than $2^{2r}$ on this set by
   $$
   2^{300E+(n-1000E+1)+2r-n}≤2^{-\sqrt n-2}.
   $$
   The failure probability of the good set is at most another $2^{-\sqrt n-2}$ per side. Adding both sides gives $2^{-\sqrt n}$.

The [original size bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/FromRules.lean#L39-L52) gives $\sqrt n≥10^{14}$, so $E≥\lceil\sqrt n\rceil+4$ throughout. The revised count supplies both required sides except on the permitted fraction of inputs. Choose one product per cell and trim as above. Uniformity on each cell and constancy of the circuit then give exactly the [same agreement estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L34-L65). No new graph bound or explicit extractor assumption enters.

## The weaker test really admits more functions

Take the [existing extractor](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/RandomExtractors.lean#L145-L157) of error $1/n$. Set it to zero on one subspace $H_0$ of dimension $r$. Put $K=\lceil 2^E\rceil$. On any uniquely represented pair with sides of size at least $K$, at most $|H_0|≤2K$ of at least $K^2$ entries change. The error is at most $1/n+2/K≤2/n$, since the same source gives $E≥30\log_2 n$. But $A=B=H_0$ is an allowed original test with bias exactly $1/2$. The modified function fails the original hypothesis while the gate lower bound above applies. This construction uses existence at each length. It makes no polynomial-time claim.

## Reproduction and scope

Run `sh audit-dec27/orbits143/replay.sh` from the audit root with Lean 4.34.1 and Python 3.10 or newer.

[Fibers.lean](Fibers.lean) uses [the previous Boolean model](../../v1-audit/143/Partition.lean). It proves the partition and constant multiplicity from the view equations, coverage and uniqueness given complementary sections, the size and rounding inequalities and the effect of changing a subspace. The [runner](replay.sh) checks [15 new reports plus three prior ones](expected.log). [finite.py](finite.py) independently enumerates [all two-bit view partitions, three-bit Boolean views up to relabeling, and a six-bit parity test](finite.log).

[Bridge.lean](Bridge.lean) independently proves the partition of distinct sums and the exact multiplicity on the original [products of alternatives](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L89-L115). Given the source's `Combinable` hypothesis, each represented input has an explicit bijection from the simultaneous shifts that preserve its product to the pairs representing that input. The [native runner](replay-bridge.sh) checks [seven reports](expected-bridge.log). Use absolute paths.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build FiveNGates.Decompositions
lake env sh "$AUDIT/audit-dec27/orbits143/replay-bridge.sh" "$SOURCE"
~~~

The basis and coset choices, the application of the source inequalities with the new cutoff, and the final agreement estimate are written arguments. The checks do not rebuild the full circuit proof. The stronger conclusion uses its construction and need not follow from the abstract decomposition predicate alone.
