# Note 181 · Can the identity fail the filter on a strongly connected graph?

**Yes.** The two disconnected components in [finding 84](../../levels-and-shifts/Decision.md) are unnecessary. On a strongly connected graph we can say exactly when a signed matrix for the identity will be rejected at every positive lag. The obstruction is a column that mixes cyclic classes.

This still leaves [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Statements.lean#L14-L22) intact. Given a positive chain, the [bounded-witness theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies.lean#L92-L99) produces **some** filtered, realizable pair. Its first matrix need not be the one we started with. The [negative search](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm.lean#L32-L53) must obstruct all eligible pairs. The [two searches](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm.lean#L105-L114) and [final theorems](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Main.lean#L15-L20) decide the question about the input shifts. Rejecting one representation cannot settle it.

## The four vertices

Let J be the two-by-two all-ones matrix, I the identity of the indicated size, and use the following two-by-two blocks.

```text
A = [ 0  J ]       R = [ I  H ]       H = [  1 −1 ]
    [ J  0 ]           [ 0  I ]           [ −1  1 ]
```

Edges go from each side to the entire opposite side. All vertices communicate in one or two steps. Every closed walk has even length and each vertex has a two-step return. The period is two. Since JH = HJ = 0, we have AR = RA = A. Thus R and I induce the same [module map](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/reducible.tex#L5-L7), namely the identity. At every positive lag ℓ, taking S = A^ℓ satisfies the four [signed equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Equivalences.lean#L92-L98).

Column 3 of R has nonzero entries in rows 1 and 3, on different sides. Whatever complement S is chosen, row 3 of S has a nonzero entry, say in column k, since SR = A^ℓ has no zero row. For the [filter](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Signs/Definitions.lean#L11-L17) to pass, both (RS)₁ₖ and (RS)₃ₖ must be nonzero. But walks of the same length starting on opposite sides cannot end on the same side. Thus every complement fails. With I in place of R, the same S = A^ℓ passes at every positive even lag.

## Exact criterion for a fixed representative

Let A be a nonnegative integer adjacency matrix of a finite strongly connected graph with a cycle. Write d for its period. Number the cyclic classes modulo d so that every edge advances by one class. The restriction of A^d to each class is primitive, so all sufficiently high powers of A with exponent divisible by d have full support within each class and zero entries between classes. These are the [pieces in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/algorithm.tex#L9-L16) for this graph.

Consider a signed integer R commuting with A and representing the identity **without an extra shift**. Equivalently A^t R = A^t for some t, and then for every sufficiently large t. A lag is eligible if a signed S exists satisfying the four equations for A and itself.

* If R has an entry between different classes, some column j has such an entry. It also has a nonzero entry in its own class, since the positive diagonal entry (A^t)ⱼⱼ must survive in (A^t R)ⱼⱼ at large multiples t of d. A row of S cannot vanish since SR = A^ℓ has no zero row. The two paths through j would force one endpoint to be ℓ classes ahead of two different starting classes. That is impossible, so no eligible pair passes.
* If R respects the classes, take any sufficiently large multiple ℓ of d and S = A^ℓ. Both products equal A^ℓ. Its support is the equivalence relation of belonging to the same class. That support is transitive, and every two-step contribution in either order lies in it. The pair passes.

In particular eligible lags always exist. For a primitive graph every such R eventually passes with this choice of S.

## When does a bad representative exist?

**Exactly when at least two diagonal blocks of A^d are singular.** This is a statement about the identity with the convention above.

For necessity, put H = R − I. Both A^t H and H A^t vanish at large multiples t of d. Wherever the corresponding block of A^d is invertible, its entire block row and block column in H must be zero. With at most one singular block, no off-class entry is possible.

For sufficiency, work over the rationals. Choose a multiple t of d at least the matrix dimension. The kernel and image of A^t are complementary because the ranks have stabilized. Let P project onto that kernel along the image. It commutes with A, is block diagonal, and has a nonzero block in each singular class.

1. If AP is nonzero, it lies entirely between different classes since d ≥ 2. Use a nonzero integer multiple of AP clearing the denominators as H. Both products with A^t vanish.
2. If AP = 0 then PA = 0 as well. Take a nonzero column v of P in one singular class and a nonzero row w of P in another. Clear denominators in the outer product vw to obtain H. Its support crosses classes and AH = HA = 0.

In both cases R = I + H commutes with A, represents the identity and fails the fixed-representative test above. A one-vertex primitive block is positive and invertible, so this requires at least four vertices. The example attains four.

## Reproduction

From the audit root with Lean 4.34.1 installed, run

```sh
sh audit-dec27/classes181/replay.sh
```

[Classes.lean](Classes.lean) checks the two general support implications and the four-vertex argument with explicit integer matrix products. It checks all positive lags by induction, all complements, and the passing identity replacement at all positive even lags. The [runner](replay.sh) compares [12 axiom reports](Classes.log). The cyclic decomposition, module interpretation and general singular-block criterion are written arguments. The original [native check](../../levels-and-shifts/Representative.lean) uses the upstream definitions for the disconnected example. This new check uses Std and restates the signed equations and filter for four vertices.
