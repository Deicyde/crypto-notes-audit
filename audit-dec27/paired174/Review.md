# Note 174 · Two inputs that force opposite branches

**A swap of two positive literals changes satisfiability without changing how often any signed variable occurs.** This tests the actual split in [Theorem 11.7](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L109-L119). The [previous matched inputs](../../note-174-automation/README.md#what-if-the-machine-knows-all-the-lengths-for-free) were both unsatisfiable. They tested an algorithm writing proofs. Theorem 11.7 asks an algorithm to write a *formula*.

## The pair

Start both formulas with seven clauses on variables 0, 1 and 2. Use every choice of signs except the all-positive one. Finish with the following two clauses, all literals positive.

| Input | Eighth clause | Ninth clause | Satisfying assignments on the six variables |
|---|---|---|---|
| U | 0 ∨ 1 ∨ 2 | 3 ∨ 4 ∨ 5 | 0 |
| S | 0 ∨ 1 ∨ 3 | 2 ∨ 4 ∨ 5 | 3 |

Here each number denotes a variable. U rules out every assignment to 0, 1 and 2. For S, set 3 and 4 true and the rest false. Both formulas have 27 literal occurrences. Each clause uses three different variables. All nine clauses are distinct even if literal order is ignored.

[Pair.lean](Pair.lean) checks the witness, impossibility for U, clause conditions, a permutation of the signed literals and equality of all additive costs that charge according to signed literals and clause widths. [Padding.lean](Padding.lean) adds any number m of shared clauses at the front to both formulas, using three new variables per clause. The names start at k + 6. The order puts the highest-numbered triple first. The proof checks both truth values, the distinctness conditions, equal costs and the common count 3m + 27 for every k and m. The first variable can exceed any deadline based on the literal count alone.

[Upstream.lean](Upstream.lean) imports the [original CNF definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L9-L31). Its final statement checks both width premises, both literal counts, the two opposite answers and the signed permutation for the entire family.

## Why a proof-search reduction must distinguish them

The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L119-L128) gives a fixed constant C. If the two inputs led to the same output of N literals, the satisfiable input would give an ordinary resolution refutation of at most CN lines. An [upstream conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution/Basic.lean#L47-L53) gives a parity-resolution refutation with the same number of lines. The unsatisfiable input would require at least $2^{N^{1/100}}$ lines in that system. For all sufficiently large N these bounds conflict. The condition N ≥ 3m + 27 lets us reach that region by choosing m first. This argument makes no claim about the size of the hidden threshold or the output on the original nine clauses.

The [unary encoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L23-L39) makes this a tape-reading test. A positive occurrence of variable v costs 2v + 6 bits including the list tag. A negative occurrence costs 2v + 4. Each clause adds two further bits and the whole formula one. The nine clauses cost 229 bits. Prefix triple i adds 62 + 6k + 18i bits, for i from 0 through m − 1. Thus the two inputs have the same bit length

$$B = 229 + 9m^2 + (53 + 6k)m.$$

The final two clauses including the formula terminator occupy 71 bits. Their first 21 bits agree and the next bit differs. So the first disagreement occurs at bit B − 49, counting from 1. A deterministic sequential machine producing different outputs on both tapes must reach that cell on both runs. The same argument applies if it is given their common length and signed occurrence counts in advance. With m fixed above the threshold and at least 1, increasing k rules out any time bound depending only on the literal count. Even at k = 0, with consecutive names, the input distance to this cell grows quadratically in the number of literals.

## What the native Lean proof adds

[Transfer.lean](Transfer.lean#L18-L33) splits the original `DenseCNF.ProofSearch` proposition by definitional equality. It keeps the entire output requirement, including both proof-size inequalities, and drops only the time requirement for the separation argument. Its [threshold and conversion](Transfer.lean#L71-L112) actually show that **any sufficiently large satisfiable input has a different output from every unsatisfiable input** of the allowed width. Only the satisfiable input needs the size lower bound.

[Prefix.lean](Prefix.lean#L107-L158) then proves both runs visit the first differing cell, even if the machine is chosen after seeing the pair. The two deadlines may differ. For every proposed time bound depending on the literal count alone, and every minimum count, there is one pair above that count on which no single machine meets both deadlines. The two inputs remain indistinguishable to any machine selection rule based on their common length and signed occurrence counts.

For consecutive names, [WordLength.lean](WordLength.lean) and [Consecutive.lean](Consecutive.lean) verify the exact bit cost using the upstream encoder. They prove that for all sufficiently large m, **both runs require at least L²/4 steps** for L = 3m + 27 literals. Neither the sparse names nor an exceptionally long first variable is needed for this quadratic bound.

These are implications from the output conditions. They do not rebuild the construction of the reduction. [Independent Python checks](check.py) exhaust all 64 assignments on the base variables and verify the encoding calculation on [30 pairs](check.log). The finite check does not determine how large m must be for the output gap.

**Finding 71 remains a distinction about time measurement.** The [original polynomial-time definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L25) charges all B bits. The lower bound is consistent with that budget. The paper does not explicitly demand a tape running time depending only on the number of literals for arbitrary variable names. This test also leaves the [random-formula lower bound](../../v1-audit/174/README.md) intact.

## Reproduction

Run from this directory with Lean 4.34.1 and Python 3.10 or later. The script compiles the pinned CNF definitions in a temporary directory and checks the axiom reports against [expected.log](expected.log). No Mathlib build is needed for these three modules.

```sh
sh replay.sh /absolute/path/to/crypto-notes
python3 -B check.py | diff -u check.log -
```


For the gap and the sequential time bound, start at the pinned upstream checkout with AUDIT set to this audit repository’s absolute path.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build DenseCNF.ProofSearch.Writing DenseCNF.Statements Shared.Complexity.PolyTime.Bridge Shared.LinearAlgebra.GrowthTactic
lake env sh "$AUDIT/audit-dec27/paired174/branches.sh" "$SOURCE"
```

The [second runner](branches.sh) builds seven modules, including [the earlier sequential machine check](../../note-174-automation/InputCost.lean), and compares [56 axiom reports](branches.log). These include the shared input lemmas of the first replay. The recorded log combines the individual successful compilations, with the machine check taken from the independently matched [automation replay](../../note-174-automation/expected.log).
