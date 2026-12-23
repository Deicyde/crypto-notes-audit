# Note 174 · The time bound depends on how variables are numbered

**Changing one variable name can make the output of the verified proof-search reduction arbitrarily large while the input still has three literals.** With binary names, one example fits in 93 bits, yet the construction produces at least 2²⁵⁸ literal occurrences. The formal theorem uses unary names. Under that convention the same input already uses more than four billion bits.

This is an encoding limitation of the particular map in Theorem 11.7. The paper's existence claim and the hardness result survive. The separate main theorem on random formulas does not use this map.

## Which length does the proof use?

[Section 11.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L107-L124) defines formula length as the number of literal occurrences and states that a polynomial-time map takes a 3-CNF F to an unsatisfiable formula of length N ≥ length(F). For a satisfiable input, the result has a short resolution refutation. For an unsatisfiable input, every refutation over parities has at least 2^(N^(1/100)) lines.

[Lean's statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L115-L128) retains that literal count in both conclusions. It also says explicitly that names are unary on the Turing machine's tape. Its [polynomial-time predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L25) uses the full encoded input length. The shared library has [different encodings for ordinary and binary natural numbers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L119-L145). There is no reason to infer that the proof also covers arbitrary sparse binary names without first renumbering the inputs.

## Two tests

For any r ≥ 1, use the three distinct variables $x_0$, $x_1$ and $x_{2^r}$. For the first input take their positive disjunction. For the second take all eight sign choices as clauses. Every assignment falsifies one of those eight clauses. Both inputs have exactly three variables for every r.

| Input with the largest index 2³¹ | Input literals | Bits using the shared binary name format | Minimum output literals |
|---|---:|---:|---:|
| One satisfiable clause | 3 | 93 | 2²⁵⁸ |
| Eight contradictory clauses | 24 | 713 | 2²⁵⁸ |

The table gives lower bounds on what the map must **write**. No huge output was constructed.

[The proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch.lean#L22-L44) uses `reduce n₀` with a fixed threshold n₀. The [construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Reduction.lean#L54-L79) computes

    n = n₀ + number of literals + number of clauses + sum of variable indices + 1.

Thus n ≥ 2^r. It uses ℓ address bits with 2^ℓ ≥ 4n³. The [exact output count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Formula.lean#L109-L131) and [preservation under the final renaming](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Renaming.lean#L13-L15) give

    N ≥ 64 (n 2^ℓ)² (ℓ + 6) ≥ 1024 n⁸ ≥ 2^(8r + 10).

The lower bound holds for **every** threshold n₀. It rules out any output bound in terms of input literal count alone for this particular map. Increasing r adds only linearly many bits to either binary input. The output eventually exceeds every polynomial in that length.

## What fixes it

Before applying the map, relabel each variable by the position of its first occurrence and keep only one copy of the empty clause if it occurs. This takes polynomial time in the full input encoding, including the time needed to read the names. On arbitrary CNFs the checked normalization preserves satisfiability, the width bound and the literal count L, and ensures

    n ≤ n₀ + L² + 2L + 2.

Each name now fits below L and there are at most L+1 clauses. The original time guarantee applies to a unary input of polynomial length in L. Both sides of the theorem transfer because they depend on satisfiability and literal count. The [NP-hardness proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L28-L58) already composes polynomial-time maps in the given encoding.

## What Lean checked

[ProofSearch174.lean](ProofSearch174.lean) uses the pinned source definitions of CNF, literal count, the construction's depth parameter, binary trees and their bit serialization. The check instantiates the binary name encoding following the shared library's list and pair definitions. It proves the two input cases, their bit counts, both growth claims, and the normalization properties. The logarithm, the number of addresses and the output formula are linked by the two inequalities in `SizeData`. The accompanying [source extractor](make_check.py) verifies that the corresponding displayed estimates and the selected map occur in the pinned revision. I checked their application by inspection. The standalone harness does not rebuild Mathlib, reprove those upstream estimates or formalize a Turing machine for normalization.

Run the following commands in this directory. The first command is optional when the generated Lean file is already present. Pass the path to a local clone of the upstream repository containing commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

```sh
python3 make_check.py /path/to/crypto-notes
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false ProofSearch174.lean
```

[Saved Lean output](ProofSearch174.log)
