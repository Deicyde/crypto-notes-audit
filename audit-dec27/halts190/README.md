# Note 190 · Which extra answers can the weaker simulator allow?

**The source search and the verified simulator together rule out extra visits.** This confirms the [divergence recheck][prior] and leaves [Theorems 5.1 and 1.1][main] intact. We also checked what happens if one relies only on the [weaker evaluator statement][weak]. The distinction matters even when the paper’s outer wiring and the specified successor and predecessor functions stay fixed.

Fix an injective computable listing $0=x_0,x_1,\ldots$ of $\Delta$ as in the [paper][cycle]. Use its line $L$ of type $(1,1)$, a successor evaluator, a reversed predecessor evaluator and the move from counter 3 to counter 2. Require each evaluator to give the specified result on **every defined input**. Even if we also require all positive and negative iterates of $(L,1)$ to exist, the possible sets

$$
B=\{n : (L,2^n)\text{ occurs strictly before }(L,1)\}
$$

are **exactly the computably enumerable sets disjoint from $\Delta$**. This describes a limitation of the weaker interface. The [full paper lemma][lemma] forces $B$ to be empty.

For example, use the doubled listing from [finding 100][example] and take $B=\{1\}$. The backward walk now passes through $(L,2)$ before it runs forever inside an evaluator. This produces the same false positive without rewiring the paper’s cycle. Only the choice of evaluators changes.

## What the actual construction guarantees

[The round proof][round] uses a predecessor program sending $x_{i+1}$ to $x_i$. The statement invoked there promises only these successful runs. But the [proof of that statement][search] obtains a stronger search contract first. For input $n$ its witness test is $x_{i+1}=n$.

* If any witness exists, some witness gives a run ending in the register vector $[0,x_i,0,\ldots]$.
* **Any** final state implies that a witness exists. At zero, injectivity and $x_0=0$ exclude every witness.

[Determinism][program] and uniqueness of the witness therefore give the exact graph of final register states. Retaining this contract before weakening it supplies precisely the hypothesis of [fullEval][full] for the predecessor partial function. Its simulator uses the same [simulate, copy and reverse construction][bennett]. This explains why one can keep the source search. It does not identify a canonical witness of the published existential theorem.

Reversing the [move][move] on $1$ returns $1=3^0$. The predecessor simulation then has a successor at every reachable point and cannot cross the free exit. The actual [Lean proof of Proposition 5.3][guard] separately avoids any past by changing the main line to type $(2,1)$ and keeping its odd input free. Neither argument assumes that every witness of the weaker statement has the stronger behavior.

## Why precisely these sets occur

**Necessity.** Each specified round gives a nonempty path between successive marked points with no intervening visit to $L$. By [determinism][step], these trips exhaust the forward walk. It never returns to $(L,1)$ at positive time. If a strict backward visit were also forward reachable, concatenation would give such a return. To enumerate the backward visits, follow the unique predecessor when it exists. Only finitely many valid ports are needed. The wire relation in Lean is on integers, but steps use only remainders, so its restriction is a finite table that can be fixed once. This proves disjointness and enumerability.

**Realization.** Enumerate an arbitrary such $B$, ignoring repetitions and blanks. Write $b_i$ for the $(i+1)$-st distinct value when it exists. Link successive entries of

$$
\cdots\longrightarrow b_2\longrightarrow b_1\longrightarrow b_0
\longrightarrow x_0\longrightarrow x_1\longrightarrow\cdots .
$$

Only occupied slots and the links between them are used. The graph and its transpose are single-valued. Both are enumerable, since the forward links can be printed in order while the other links are printed as their entries appear. No decision about the end of the list is required. Searching the two graphs gives partial computable functions. They extend the original successor and predecessor, so [the exact program theorem][exact] and [fullEval][full] supply admissible witnesses of the weaker requirements.

For each link $i\to j$ the three component passages give
$2^i\to 2^i3^j\to3^j\to2^j$. The middle passage uses the [reversed][reverse] predecessor computation. Wires preserve the value at a port. The components are disjoint and the connecting wires include a departure from and return to $L$, even if a component takes zero internal steps. This gives the local trip condition in [Past.lean](Past.lean).

If a marked exponent $j$ has no incoming link, the reversed move takes $2^j$ to $3^j$, after which the predecessor simulation runs forever. The finite initial segment off $L$ together with the reachable points of that simulation gives the region in the local condition `Cycle.stay`. Thus when $B$ is empty or finite the backward walk keeps going after its last main-line visit. For infinite $B$ there is always another finite reverse trip. The strict backward visits are exactly the $2^{b_i}$, and the forward visits are exactly the $2^{x_i}$.

There is no hidden port assumption here. Although [the Lean gadget type][ports] uses integer port labels, both functions just constructed have nonempty domains. One successful [passage][step] already exhibits both designated ports as actual remainders. Any out-of-range wires can be discarded.

## Consequence for the main result

[The earlier group calculation][criterion] identifies the special words accepted by the resulting subgroup with the union $\Delta\cup B$. If that union were decidable, the complement of $\Delta$ would be enumerable as the union of $B$ and the complement of the union. This contradicts undecidability of the enumerable set $\Delta$. Thus extra visits can spoil the **literal list encoding** while preserving the [fixed-subgroup conclusion][statement]. The [halting example][halting] uses the guarded construction and retains exact answers.

## Verification boundary

Run **sh replay.sh** with Elan and Lean 4.34.1. The [runner](replay.sh) compares 20 strict axiom reports against [expected.log](expected.log). [verified.log](verified.log) records a second run.

[Past.lean](Past.lean) adapts the [while-program rules][program] under [CC0][license], specializing register updates to natural numbers. It proves the search implications, the first-occurrence construction for arbitrary streams, partial bijectivity, and exact visits and continued movement in both directions from the displayed local passage conditions. Its converse disjointness proof uses just determinism and the original forward trips. The proof uses Std. The computability of the enumerations, application of the earlier evaluator proof, verification of the local conditions for the paper’s wiring and transfer to subgroup membership are written arguments. This replay does not rebuild Mathlib or the upstream group proof.

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/71d6f2f603992e191e98084a5eacb806fe0a5aca/v1-audit/190/Divergence.md#L1-L24
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Main.lean#L23-L33
[weak]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Orbit.lean#L27-L38
[cycle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/tex/one-relator.tex#L96-L102
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/tex/one-relator.tex#L81-L94
[example]: https://github.com/Deicyde/crypto-notes-audit/blob/71d6f2f603992e191e98084a5eacb806fe0a5aca/v1-audit/190/README.md#L13-L19
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Orbit.lean#L44-L60
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Minsky.lean#L78-L100
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/WhilePrograms.lean#L9-L64
[full]: https://github.com/Deicyde/crypto-notes-audit/blob/71d6f2f603992e191e98084a5eacb806fe0a5aca/v1-audit/190/Divergence.lean#L164-L210
[bennett]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Bennett.lean#L145-L154
[move]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Gadgets.lean#L121-L128
[guard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Orbit.lean#L130-L137
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Networks.lean#L38-L82
[exact]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Minsky.lean#L106-L121
[reverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Networks.lean#L111-L131
[ports]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/Networks.lean#L95-L107
[criterion]: https://github.com/Deicyde/crypto-notes-audit/blob/71d6f2f603992e191e98084a5eacb806fe0a5aca/audit-dec27/guard190/README.md#L13-L37
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/Statements.lean#L17-L22
[halting]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator/SquareRoot.lean#L90-L102
[license]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/README.md#L5
