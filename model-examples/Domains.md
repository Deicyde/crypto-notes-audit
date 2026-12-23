# What goes in and what comes out

## Note 148

**Which list lengths are covered?** The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/README.md#L5) says “For lists of any length” when describing the quantum query upper bound. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/intro.tex#L7-L9) takes the length to be a power of two. Lean [indexes positions by strings of *k* bits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L21-L42), so [the two query statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L18-L27) quantify over lengths 2ᵏ.

Length seven illustrates why extending the domain needs a convention. Two rows of seven signs disagreeing in *d* places have dot product 7 − 2*d*, which cannot be zero. There is no seven-by-seven orthogonal matrix of uniformly scaled signs of the specified form.

Suppose we extend each list to eight entries. Here are the two lists before padding.

```text
x   + + + + + − −
y   + + + − + − −
```

| Sign appended to both lists | Unnormalized Walsh sum | Final score | Answer |
|---|---:|---:|---|
| +1 | 0 | 0 | No |
| −1 | 16 | 16/(8√8) = 1/√2 | Yes |

The no case requires magnitude at most 1/100. The yes case requires a score at least 3/5. [Lean](148/PaddedSigns.lean) checks the sums and both thresholds by exact integer inequalities. [Output](148/PaddedSigns.log).

These are two hypothetical extensions. The authors specify neither rule. Both length-eight inputs have unambiguous answers and the seven-entry prefixes alone have no answer under the stated definition. Qualifying the overview with “any power-of-two length” would resolve this.

## Note 155

**A reported minimum of zero can mean that no program exists.** The [comment above five size functions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L119-L142) says their candidate sets are never empty. The definitions accept [any type of input indices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L49-L64). The referenced [attainment theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L43-L54) requires a finite one.

Index the input bits by the natural numbers. Accept exactly when **every** bit is zero. For any proposed finite program, choose an index larger than every index on a label. Compare the all-zero input and the input with just that bit set. Every label gives the same result, yet the required answers differ.

* For [finite graphs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L16-L23), the [available edges](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L71-L85) agree. This preserves paths, path parity and every weighted path sum.
* For [span programs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L93-L117), the finite list of available rows agrees, so the target belongs to the same span in both cases.

Consequently the candidate sets for `RS`, `NBP`, `ParityBP`, `AP` and `SP` are empty on this predicate. The natural-number convention `sInf ∅ = 0` gives all five a value of zero. There is no program of size zero computing it.

[Lean](155/InfiniteLabels.lean) reuses the literal definitions and proves the indistinguishable inputs exist for **every** finite list of tests and any decision based on them. [Output](155/InfiniteLabels.log). The application to the five programs follows from reading their definitions. The file does not import the five Mathlib-based models. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/models.tex#L5-L10) studies finite inputs, so the remedy is to qualify the comment with the same finiteness condition as the theorem.

## Note 207

**One output bit versus a full remainder.** After explaining how to compute individual binary digits, the [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/README.md#L13) says “a polynomial of degree less than *D* can compute the count modulo *D*.” The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/digit.tex#L3-L5) states the per-digit version. The [formal condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Definitions.lean#L40-L41) means that the residue determines the output. Even a constant output qualifies. [CountingInBinary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L79-L83) bounds the degree of each Boolean function of the residue.

On three bits, the number of ones modulo four can be 0, 1, 2 or 3. No single binary output can recover all four. Two polynomials suffice. The low bit is the XOR of the three inputs. The high bit is the XOR of their three pairwise products. Combining the bits as low + 2 × high recovers the remainder on every input.

[Lean](207/CountBits.lean) proves that no Boolean function has such a decoder and verifies the two-bit construction. The [Python check](207/polynomial_counts.py) tests all 256 pairs of a one-bit map on residues and a decoder and confirms the construction on all eight inputs. [Output](207/polynomial_counts.log). The surrounding discussion of digits makes the intended reading plausible. The precise wording would be “each digit of the count modulo *D*.”

The script also checks why [the upstream finite calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/code/check.py#L47-L56) needs only half the polynomials. Adding a constant one reverses every sign and preserves the absolute correlation. That reduction is sound.

[All examples and reproduction instructions](README.md)
