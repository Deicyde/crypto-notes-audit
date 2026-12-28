# Notes 214 and 218 · Which conclusions use the protected row?

**We rechecked the three main statements of Note 214 and the minimum cover theorem of Note 218 in Lean.** In the submitted proofs, all four use the same result about splitting matrices. We also removed its last guarantee and got Lean to prove two of the original statements again. Their hypotheses and conclusions are unchanged.

The [refinement][refined] lets the caller name one row that must be kept out of the determinant. We tested how far an error confined to this choice could travel. The check found no error in the choice itself.

| Result | What the submitted proof uses | What remains if the guarantee is removed |
| --- | --- | --- |
| [214, Theorem 1.1][graph] on three-element lists | [One-variable rows][single] get their variable back from the determinant. The caller ignores the protected row. | The alternate Lean proof establishes the original statement. [A separate graph argument](Weighting.md) also handles the exceptional tree components without the one-variable saving. |
| [214, Theorem 1.2][criterion] on avoiding linear equations | The [tight sets][tight] supply a common row. The argument uses its exclusion from the determinant to preserve the required multiplicity. | The deletion alone leaves this step unjustified. The [two-copy reduction](../218/Review.md) gives a separate written argument. |
| [214, Theorem 1.3][split] on square matrices | The [matrix application][square] uses the determinant and the complementary monomial and ignores the protected row. | The alternate Lean proof establishes the original statement. |
| [218, Theorem 1.1][cube] on the fewest hyperplanes | The [lower bound][lower] calls [Theorem 1.2 on binary lists][binary]. The [pairing construction][pairing] gives the upper bound independently. | The lower bound has the same dependency as Theorem 1.2. The [doubling argument](../218/Review.md) also applies directly to covers. |

## What Lean checked

All four original proofs invoke the implementation of Theorem 4.1, named `exists_refined_split`. Looking only for uses of its public wrapper `refined_splitting` would miss those calls. Similarly, importing the square splitting theorem in a file concerning covers does not imply that the minimum cover theorem uses that result.

[The dependency trace](chain.log) starts at each theorem and follows names referenced by its proof term, including auxiliary declarations. It reports the reachable names from a fixed list. [The checker](Trace.lean) follows declaration values in both source bundles. It skips Mathlib and earlier imports because they cannot refer to these later declarations. A positive result shows a reference in the compiled proof. It does not show that the cited lemma is mathematically necessary.

[The alternate proofs](omit.py) use [the first basis lemma][kept] directly, with no designated row argument. They reconstruct the determinant and polynomial conclusions and pass them to the graph and square proofs. We changed the calls in copies of the pinned proofs, kept the original propositions, and checked that both new proofs reach the first basis lemma and neither reaches the protected version or the original refined implementation. Both still require the common differential identity. This test would not rescue either proof from an error in that identity.

For the last passage from fractions to polynomials, [a separate equivalence](Extraction.md) checks that Lean and the paper keep exactly the same candidates, including candidates with excess capacity. For the passage from one face of a cube to the next, [the face analysis](../218/Growth.md) checks the effects of coinciding restricted equations.

## Replay and limits

Run `sh replay.sh /path/to/crypto-notes` from this directory with an absolute Lean search path for the pinned Mathlib dependencies. [The script](replay.sh) compiles [28 source modules](combine.py) together, then [31 further modules](downstream.py) together with the variants and the trace. The source comes from the pinned Git objects. We used Lean 4.34.1 with warnings treated as errors. To limit repeated import costs we saved the state just after importing the first bundle and reused it for the second. The replay script requests fresh imports. We examined the axiom reports for all four original statements, the pairing construction and the two alternate proofs. The trace is a check of proof dependencies, separate from the written arguments.

The combined source preserves the declaration bodies of the original proofs and places each module in its own section. It changes import boundaries and can expose additional declarations or automation to a proof. We did not run a separate-file Lake build or check every project in the repository.

[refined]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Refined.lean#L100-L128
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L15-L21
[single]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L86-L105
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L40-L47
[tight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L44-L72
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L56-L63
[square]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Splitting.lean#L24-L37
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L18-L20
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L19-L35
[binary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/CrowdedSet.lean#L31-L39
[pairing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Main.lean#L21-L27
[kept]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/ReadingOff.lean#L67-L79
