# Note 163 · Does Appendix B.1 land in the formal input set?

**Sometimes the output falls outside the formal input set for both possible answers. Theorem 1.1 still holds up to this test.** The [paper][paper] describes one reduction. [Lean explicitly strengthens the input restriction][readme] and proves its result using another reduction. The distinction matters if one tries to use the printed construction as a witness for the stronger statement.

## An input with only two clauses on each side

Take the clause $(z_0\lor z_0\lor z_0)$ twice. In a second formula, negate all three literals of the second clause. Setting $z_0$ true satisfies the first formula. The second requires $z_0$ to be both true and false. Either ordering satisfies the [input promise][input].

| Construction | First printed name | Largest printed name | Clauses | Meets the formal ceiling? |
|---|---:|---:|---:|:---:|
| Appendix B.1, decimal | 100 | 112 | 38 | No |
| Upstream Lean | 101 | 113 | 1,900 | Yes |
| Same 38 clauses with smaller names | 10 | 22 | 38 | Yes |

Only 13 names occur in each version. The [formal writer][writer] puts the **largest printed number** in the first header field. With the original numbers the header reads `p cnf 112 38`. The formal 3-SAT and paired xSAT problems both require the first field to be at most the second. Plain SAT has no such restriction.

As a separate check, we parsed the emitted decimal clauses back into signed integers and tried all 8,192 assignments to the 13 names. With either numbering of the 38 clauses, the first output had 210 satisfying assignments and the second had zero. The texts were 635 bytes each before the shift and 520 bytes each afterward.

Could a different formula or a different split between the two formulas give the same bits? [Header.lean](Header.lean) proves that equal DIMACS texts force both counts to agree, even after appending arbitrary bits to each text. This rules out **every** alternative witness for either answer. No assumption of unique parsing for arbitrary formats is needed.

## Exact scope

Let $m=2^\lambda$ and let $q$ be the first **printed** name. [Indices.lean](Indices.lean) uses three ranges of $m,9m,9m$ clauses in that order. With input indices below $m$, the remainder in the upstream copy operation leaves them unchanged. The largest name is $q+6m$. Every clause has three distinct variables, and changing $q$ preserves satisfiability.

[Targets.lean](Targets.lean) proves that for every promised pair the correct label belongs to the formal DIMACS 3-SAT and xSAT relations **exactly when** $q\le 13m$. The first formula always has the correct plain SAT label. The same file constructs promised pairs at every $\lambda\ge1$ and checks both orientations of the two-clause example. The parameter `a` in Lean is $q-1$.

* [How often this happens](Ranges.md) gives infinite families in every integer base above two for the formula restriction. In decimal the DIMACS header proof transfers the exclusion to the actual bits. In binary the printed construction always fits.
* [Which proof the theorem uses](Scope.md) traces the [formal construction][actual] through Theorem 1.1. It cycles through the source enough times to meet the stricter rule. The printed map was never required to establish this stronger claim.
* [Keeping the original clause count](Repair.md) shows how to use the preceding digit width only when necessary. The Lean theorem `corrected` verifies the variable ceiling, equal digit lengths and satisfiability for all bases. The local access bounds for this alternative are a mathematical argument with an independent DIMACS byte check.

This is a check on a proposed objection. It supplies no new numbered defect and changes no exponent.

## Reproduction and limits

With Python 3.10 or later, Lean 4.34.1 and an absolute `LEAN_PATH` for the pinned Mathlib build, run `sh replay.sh /path/to/crypto-notes` from this directory. The [collector](collect.py) uses Git revision `a9d52cd52f439085d5bcb306a8c318cd258878e9` and compares the selected files with the checkout. It joins the complete bodies of six project modules with the original [pair definition][pair], [fixed-width lemmas][fixed] and audit proofs. The only external Lean import is Mathlib. The [replay](replay.sh) checks the [Lean transcript](Full.log) and both Python logs. All 23 axiom checks in [Trace.lean](Trace.lean) use only Lean's standard axioms.

The proof of the header property is specific to the project's DIMACS encoding. The infinite-family calculations are on paper. This run did not rebuild the full machine lower bound or mechanize a second local reduction.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L21-L29
[readme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/README.md#L44-L48
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L34-L43
[writer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L30-L58
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings.lean#L85-L101
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings/LocalEncoding.lean#L10-L17
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings.lean#L17-L43
