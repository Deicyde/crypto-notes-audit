# Note 195 · Does the regularity restriction affect Theorem 1.2?

**No.** Theorem 1.2 asks about chains of normal subgroups. The broader wording in Section 2 concerns an explanatory graph example. We independently confirmed the earlier [577-dimensional calculation](../../grid-covers/Covers.md) for the example outside the formal statement. The new Lean checks give inverse maps between its solutions and 577 freely chosen field values, assuming the stated interpolation properties.

## Check against the numbered theorem

The [paper’s definition and Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L7-L21) require descending normal subgroups of finite index with trivial intersection. This matches [ResidualChain, HasLimit and IsPChain](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L18-L56). The [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L22-L36) fixes the field first and chooses **one matrix** before the chains and the tolerance. It keeps the power-of-p index requirement for all three choices. The first chain even has normalized nullity at least one at each term.

The [construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L39-L87) uses congruence subgroups and their intersections with a second family. [Transporting the matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L104-L142) scales nullities by a fixed positive integer. The proof adjusts the tolerance for this factor. [The deduction of chain dependence and a noninteger limit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L19-L32) uses limits at least one, zero and strictly between zero and one. None of these steps needs the ring example or an irregular quotient.

The [illustration in Section 2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L3-L14) speaks about every further cover. The final quantifier of [RingExample](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L139-L147) assumes normality in the original grid group. [Finding 55](../../additional-checks/Graph-covers.md) correctly separates the two domains. It supplies no counterexample to the numerical bound.

## Why the bound survives on arbitrary further covers

Let n ≥ 1 be the ring length and m ≥ 1 the number of copies in a finite cover of that ring. Identify the fiber over each line with an m-element set, independently for each line. Any edge then matches the two fibers by a bijection. Coordinates x and y in [Ring.lean](Ring.lean#L33-L72) are the row label b and column label a in the [upstream matrix equation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Matrix.lean#L18-L33). Going from column to row advances one angle exactly on A × A. Write B for the other half of the field.

1. A line of degree at most 16 is determined by 17 distinct evaluations. This follows by applying the [polynomial zero lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Background/PolynomialFunctions.lean#L32-L50) to the difference of two lines.
2. Record a 17 × 17 grid in B × B at angle zero on every copy. [The propagation proof](Ring.lean#L89-L133) first determines the sampled rows. Their evaluations determine the sampled B columns, then all rows and all columns at this angle. The A × A matchings determine the next angle’s sampled A rows. Repeat.
3. [The resulting injection](Ring.lean#L141-L181) permits at most 64<sup>289m</sup> solutions. The constraints are linear over the 64-element field, so the dimension is at most 289m. Dividing by nm gives **at most 289/n per sheet**, sufficient for the paper’s 1024/n. No assumption on the deck group enters the propagation proof.

## The single switch

In the [4,096-sheet example](../../additional-checks/note195_ring.py), n = 2,048 and m = 2. First omit the crossing at (33,33) at **every** angle. The remaining matchings preserve the copy bit. Use 17 B labels avoiding 33 in the propagation proof. Every row and column needed there is still available.

For recording values, we can instead use a grid which includes 33 as its first label on each side. [The arbitrary-grid lemma](Ring.lean#L141-L150) allows this change. Extend the values independently on each copy by polynomial interpolation of degree at most 16 in each coordinate. Repeating these tables at all angles satisfies all remaining matchings. [The inverse calculation](Twist.lean#L46-L94) proves that this accounts for **every** assignment satisfying them.

Restore the omitted crossings. At angle 1 the two copies are exchanged. At every other angle the matching is the identity. This requires a single equality between the two values at (33,33). [The coordinate maps](Twist.lean#L95-L150) drop the second copy’s value there and restore it from the first. [Slots.lean](Slots.lean) proves both inverse identities with exactly 577 input coordinates. Hence there are 64<sup>577</sup> solutions, giving dimension **577** and normalized dimension **577/4096**. Each independent coordinate has 64 possible values.

## Checks and limits

* The four Lean files use Lean’s standard library. They formalize propagation, the omitted-crossing argument and the bijection. [Chart](Twist.lean#L19-L29) requires unique determination of each line and an extension of every recorded table. Ordinary Lagrange interpolation in each variable supplies these hypotheses. Relating the indexed model to the graph and using finite-field cardinality to read off dimension are written arguments. The files do not apply the upstream group-quotient definition to a nonnormal subgroup.
* [dimension.py](dimension.py) independently uses the other choice of coordinates, excluding 33. It checks interpolation on every monomial through degree 16 in a field with 64 elements. In these coordinates the switch gives a linear equation involving all 578 entries. The script checks a nonzero pivot and 577 independent kernel vectors. It works on the reduced system. [Output](dimension.log).
* The [earlier general proof](../../grid-covers/Covers.md#1-a-counting-lemma-for-finite-graph-covers) gives the stronger bound 288m + c for c connected components. [Independence.lean](Independence.lean) checks one delicate step. In a row relation, each nonzero coefficient must have a nonzero predecessor for each arrow label. Finiteness makes the support closed under every such arrow. A decreasing path to a zero coefficient at a root then rules out any nonempty support. This starts after coefficient comparison and cancellation of nonzero interpolation weights. It does not formalize the entire general bound.
* The comparison of Theorem 1.2 and its proof is by source review. These checks add evidence to finding 55 without changing the issue count.

## Reproduction

From the audit checkout with Elan, Lean 4.34.1 and Python 3.10 or newer, run the following command with Python assertions enabled.

```sh
sh audit-dec27/ring195/replay.sh
```

The [runner](replay.sh) compiles in a fresh directory, rejects placeholders, compares 24 [axiom reports](expected.log), and matches the exact field calculation against the stored log.
