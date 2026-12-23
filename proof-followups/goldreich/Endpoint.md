# Finding 69 · Does Theorem 10.2 need the two omitted values?

**No.** In Note 18, the paper and Lean give different upper limits for a parameter in Theorem 29.11(a). The authors [disclose the change](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/tex/proof/formal.tex#L19-L22). I checked where the tighter limit comes from and proved in Lean that the values used downstream fit it.

The headline [Goldreich theorem](README.md) is conditional. This finding concerns how one intermediate result is stated. It does not establish or evaluate the starting assumption.

## What differs?

Let m denote the scale in Section 29 and β a nonnegative integer measuring the requested level. Here m has a different role from the output count in Section 10. All other hypotheses of the construction still have to hold.

| Source | Upper limit on β | Example with m = 4 |
|---|---|---|
| [Theorem 29.11(a) in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/tex/proof/uniform.tex#L226-L230) | β ≤ 2ᵐ | Up to 16 |
| [Lean’s `EncryptionWorks.secure`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/General/Statements.lean#L58-L64) | β + 2 ≤ 2ᵐ | Up to 14 |

For any m ≥ 1 the two inequalities differ exactly at **2ᵐ − 1 and 2ᵐ**. The example shows the arithmetic only. It makes no claim that m = 4 satisfies the rest of the construction. The Lean statement gives no conclusion at the omitted levels from this clause alone. That does not imply the paper’s two endpoint claims are false.

**Why two?** The [translation between descriptions of the decryption game](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/General/Translation/Schemes.lean#L88-L93) budgets a factor of three in circuit size. The level β corresponds to size 2^β. Raising the level by one doubles that budget, while raising it by two multiplies it by four. The [proof of the general construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/General/Construction.lean#L23-L35) explicitly passes the extra allowance through. This is an accounting difference in an intermediate proof.

## Do the applications need the endpoints?

The [paper’s next proposition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/tex/proof/uniform.tex#L263-L276) uses two choices. In the [paper’s notation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/tex/proof/prelim.tex#L9), lg takes the integer part of a base-two logarithm. [Bounds.lean](Bounds.lean) proves the following for natural numbers.

| Application | Parameter choice | Sufficient condition for β + 2 ≤ 2ᵐ |
|---|---|---|
| Polynomial case | β = q·m for a fixed q | m ≥ 4 and m > q |
| Stronger case in the paper | t = lg λ, m = 8rt, β = 2^(4t) | t ≥ 1 and r ≥ 1 |
| Stronger case in the related Lean theorem | β = 2^⌊m/r⌋ | m ≥ 2 and r ≥ 2 |

For the first row, q·m + 2 ≤ m² once m ≥ 4 and q < m. Also m² ≤ 2ᵐ from m = 4 onward. This applies separately to each fixed coefficient, including the larger coefficient used for short inputs. For the other two rows, the exponent in β is at most m − 1. The difference between 2ᵐ and 2^(m−1) is already at least two for m ≥ 2. All three conditions hold eventually in the applications. These are sufficient thresholds for this inequality alone.

The [Lean proof that one family works for every predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/General/Main.lean#L39-L66) explicitly checks the tighter inequality in both branches before applying the intermediate result. My [standalone proof](Bounds.lean) gives a concrete sufficient threshold for the first branch and checks both versions of the second. [The axiom report](Bounds.log) covers only these arithmetic facts.

## Which formal result uses this clause?

The [general construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/project.json#L115-L134) is registered separately from [the headline theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/project.json#L21-L38). The distinction matters for interpreting this finding.

- The headline [proof entry point](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Main.lean#L1-L18) goes through `ThreeXors.InFull`. Following local imports from `ThreeXors.Paper.Main` reached 664 `ThreeXors` files including itself. None were in `ThreeXors.Paper.General`.
- As a cross-check, following imports from `ThreeXors.Paper.General.Main` reached 21 files in that namespace, including the statement with the extra two units. Its [actual application](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/General/Main.lean#L47-L66) has the required room.

[The import scan](metadata.py) follows `ThreeXors` and `Shared` source headers. It stops at other packages and does not compute kernel-level dependencies. Both proofs can share lower-level results. The import check separates the two entry points. The arithmetic check explains why the paper’s use of the construction still fits the narrower bound.

[Reproduction instructions and scope](README.md#reproduction-and-limits)
