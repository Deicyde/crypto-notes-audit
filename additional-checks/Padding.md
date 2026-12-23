# Note 192 · A large avoidable scan in the word-equation construction

**For the one-term polynomial x⁶⁴, the padding definition specifies a range of at least 36,893,488,147,419,103,231 integers.** The [Lean check](Padding.lean) includes a replacement that produces exactly the same ordered list from the names actually present.

The [theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L33-L42) promises a computable reduction from polynomials to word equations with length constraints. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L19-L24) builds in one fixed multiplication gadget. The selected [reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L42-L49) is a mathematical definition marked `noncomputable` in Lean. This is a cost of evaluating the displayed recipe literally. The theorem makes no running-time promise.

## Where the range comes from

The [padding routine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L110-L114) collects the numeric variable names mentioned in the length constraints. It enumerates the integers from zero through the **sum** of those names. It then keeps names present in the constraints and absent from the word equation. Even a name that will be discarded contributes to the range.

For one variable, the [monomial x⁶⁴](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L21-L23) becomes a list of 64 factors. The [reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L37-L49) puts one multiplication gadget on each of its 64 nonempty suffixes. The empty suffix gets a linear constraint.

Why must a multiplication gadget mention an auxiliary word variable in its length constraints? Otherwise, under the [gadget semantics](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L19-L32), the word equations are independent of the three numerical inputs and the constraints are affine equations in those inputs alone. The word equations have a solution since (0,0,0) is accepted. Every affine equation that holds at (0,0,0), (1,0,0) and (0,1,0) also holds at (1,1,0), by adding the last two evaluations and subtracting the first. That would incorrectly accept 1 × 1 = 0. The [multiplication theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L180) excludes this possibility.

Now follow any such name x in the last nonempty suffix.

| Operation | Name or lower bound |
|---|---|
| [Apply the gadget and put it in the left branch](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L69-L79) | 2x |
| [Fold past the preceding 63 suffixes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L97-L101) | Each step applies j ↦ 2j+1, so the result j is at least 2⁶³−1. |
| Put the product system on the left of the final conjunction | 2j |
| [Project auxiliary names](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L108-L110) | 4j+1 |
| [Add the one original variable in the conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L129-L137) | 4j+2 ≥ 2⁶⁵−2 |

The [copy operation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L41-L43) and [renaming of affine terms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/AffineForms.lean#L17-L18) preserve the occurrence. All names are nonnegative. The sum plus one is therefore at least 2⁶⁵−1.

## A replacement with the same output

Keep the mentioned names absent from the original equation, insert them into an ordered set and read the set out in increasing order. This handles repeated and out-of-order names without visiting the gaps between them.

```lean
def sparse (mentioned old : List Nat) : List Nat :=
  (Std.TreeSet.ofList (mentioned.filter fun n => decide (n ∉ old))).toList
```

For every pair of finite input lists, `exact_padding` proves equality of the output lists, including order and multiplicity. Every mentioned name is at most the sum, and both candidate lists are strictly increasing, so matching membership suffices.

**Verification boundary.** Lean proves the arithmetic lower bound conditional on the traced name being present and the replacement's unconditional list equality. The connection between the gadget definitions and that name is the source argument above. The test evaluates the arithmetic and the sparse replacement. It never materializes the huge range. The upstream repository was left unchanged.

[Proof and example](Padding.lean) · [Lean output](Padding.log) · [Run the checks](README.md)
