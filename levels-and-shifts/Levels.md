# Note 141 — the smaller threshold in Theorem 5.2 holds

**Finding #37 is a difference in the upstream statements. A separate Lean proof recovers the paper's claim.** Counting Taylor algebras up to isomorphism even gives a smaller sufficient level. This result concerns the existence of a solution. It does not say that the particular family supplied at a smaller level remains stable at a larger one.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/induction.tex#L23-L31) takes $K=r(2^d r)^{dr}$, $N=\max(\ell^d,3d)$ and counts all idempotent Taylor operations on all nonempty subsets of $d$ labels in $M$. The [upstream proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction.lean#L135-L155) uses the [larger bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction/ListOfAlgebras.lean#L51-L64) $2^d d^{d^\ell}$, as [disclosed](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/README.md#L49-L53). For $d=3$ and $r=\ell=2$ the three results are as follows.

| Count used in $K+N\cdot\text{count}$ | Count | Sufficient level |
|---|---:|---:|
| Upstream Lean | 157,464 | 34,971,608 |
| Paper | 36 | 33,554,756 |
| Revised Lean proof | 9 | 33,554,513 |

The [exact enumeration](tests.py) finds 1, 2 and 27 idempotent Taylor tables on fixed sets of sizes 1, 2 and 3. They give 1, 1 and 7 isomorphism classes. The paper counts $3+3\cdot2+27$. None of these levels is claimed optimal.

## Why the induction still works

Keep only idempotent Taylor tables $E$ on initial segments of sizes $2,\ldots,d$. Give each a *profile*, the truth value for each algebra $B$ of

$$
|E|<|B|\quad\text{or}\quad B\text{ maps surjectively and homomorphically onto }E.
$$

This is exactly [upstream table membership](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction/ListOfAlgebras.lean#L20-L37). Profiles agree for isomorphic tables. Conversely, testing two equal profiles on the two tables themselves forces equal sizes and a bijective homomorphism. This last characterization explains the numerical count. The Lean proof works with profile equality directly.

The new height counts distinct profiles occurring at any domain of the instance. It never increases when a domain is replaced by a smaller algebra or a quotient. When all copies of a largest nontrivial domain are replaced by proper subalgebras, that domain's profile is lost. Otherwise one remaining domain would still count its table and, by maximality, map onto it at equal size. This is precisely the case excluded by the [inductive step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction.lean#L93-L131). The proof already handles all-singleton instances separately.

The induction uses a strict height bound, so take one plus the number of eligible profiles. The extra one is paid for by a singleton table. [Paper.lean](Paper.lean) proves the inequality with $M$ by labelling each canonical table with its initial subset. Its definition of $M$ pairs a table with any subset of the same size. Reading the subset in increasing order gives exactly one correspondence between tables and operations on that subset. Finally [StableFor.lower](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Multisorted.lean#L35-L48) reduces the supplied level to the one needed by the new proof.

To compare [the paper's families](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L29-L56) to [Lean's representation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/StableFamilies.lean#L17-L44), use all full assignments restricting to the allowed tuples on each set through the given level and the empty set above it. Restriction closure follows from the test modulo 2. The [table lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L15-L27) turns each fixing pseudodistribution into the required table. Thus no extension to higher levels is assumed. Conversely, singleton families given by restrictions of a solution work at every level. In particular, existence of a stable family agrees at all three displayed levels under the hypotheses.

The [main theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L45-L61) already uses and proves the larger explicit bound of Remark 5.3. This check closes the gap for the intermediate theorem.

## Reproduction

Run `python3 -B induction.py /path/to/crypto-notes /path/to/built-mathlib` with the pinned upstream commit and its Lean 4.34.1 Mathlib. The [replay](induction.py) reads 19 upstream modules from Git into one temporary Lean file, includes [Levels.lean](Levels.lean), then repeats the upstream induction in a separate namespace. Only the namespace and two height-lemma calls change in that induction. It adds the exact paper-bound proof and checks both axiom lists. See the [Lean log](induction.log). This replay covers the induction and its dependencies. It does not rebuild unrelated algorithm or complexity modules. The finite checks are `python3 -B tests.py` and the [recorded output](tests.log).
