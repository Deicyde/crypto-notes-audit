# Note 195 · Which polynomial can be shifted?

**Two polynomials can agree through degree 63 and disagree at the constant term after adding 1 to the input.** This matters for the [summary of Lemma 5.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/README.md#L50-L52). It says the product is stopped after a finite number of factors and the row claims hold modulo xᴾ. The translation formula fails for that finite product even modulo xᴾ.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L67-L80) proves a formula for an infinite product W. It says that replacing x by x+t multiplies W on the left by u₁(t). The [Lean definition of W](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L69-L72) instead takes a finite product Wₖ. The [checked row statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L167-L185) supplies a polynomial matrix V with two properties.

1. Wₖ and V agree modulo xᴾ, where P = qᵏ. Their coefficients of x below degree P agree.
2. V satisfies the translation formula exactly.

## A one-factor example

Use the [paper's parameters and matrices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L17) with p = 2, h = 8, q = 64, d = 16 and m = 2. Write E for E₁ modulo z². It sends (0,1) to (z,0), so E ≠ 0, and E² = 0. Set y = 0 and k = 1. Since the characteristic is two,

- W₁(x,0) = I + (x⁸ + x⁵¹²) E,
- V(x,0) = I + x⁸ E.

These agree modulo x⁶⁴. Take t = 1. The constant term of W₁(x+1,0) is W₁(1,0) = I. The constant term of u₁(1) W₁(x,0) is I + E. **The difference survives reduction modulo x⁶⁴.** For V the formula holds because (x+1)⁸ = x⁸ + 1.

This happens at every positive truncation length. Each finite factor depends on x through a difference of successive powers x^(qⁱ) − x^(qⁱ⁺¹). Adding any t in the field adds t to both powers and leaves the factor unchanged. At y = 0, multiplication adds the coefficients of E, giving Wₖ(x,0) = I + (x⁸ + x^(8P)) E. The term x^(8P) disappears in the formal limit, yet its translate has constant term 1 for every finite k.

The [proof that uses the lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Extension.lean#L59-L71) extracts V and applies the translation to V. The discrepancy is in the shorthand description. A precise summary would say that the finite product agrees modulo xᴾ with a polynomial matrix satisfying the row claims. The infinite-product lemma and the downstream proof are unaffected.

[Exact polynomial check](note195_shift.py) · [Saved output for k = 1 to 4](note195_shift.log)
