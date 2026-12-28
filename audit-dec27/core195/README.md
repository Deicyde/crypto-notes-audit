# Note 195 · Taking normal cores can erase any prescribed intermediate limit

**Theorem 1.2 survives.** The paper and Lean require normality in the original free group at every level. We tested whether one can drop that restriction and recover the same answer by replacing each subgroup with the largest normal subgroup inside it. Even a strong guarantee on those replacements fails to preserve the limit.

Use the paper’s [grid matrix][matrix] unchanged. Write $L\ge 1$ for the limit on its large congruence chain. For **every real $0\le t<L$**, there is a descending sequence $Y_n$ starting at the grid group $H$ with all of these properties.

* Every step is a connected regular cover of degree $p$. Equivalently, $Y_{n+1}$ is normal of index $p$ in $Y_n$. The group permuting the sheets at each level is a finite $p$-group.
* Every nonidentity word eventually fixes **no** sheet.
* Using the same matrix on the sheets, the normalized nullities of $Y_n$ tend to **$t$**.
* The normal cores $C_n=\bigcap_{g\in H}gY_ng^{-1}$ enter **every** normal subgroup of $p$-power index. Their normalized nullities tend to **zero**.

In particular the first limit can be transcendental even with the last condition. This extends [the interval construction](../../grid-covers/Towers.md) and independently tests [an earlier pair of towers](../../v1-audit/195/Review.md) with different limits. The new point is simultaneous control of **all** finite $p$-group quotients of the cores. The proof uses a strict margin below $L$ and gives no conclusion at $t=L$ under that additional condition.

## What the main theorem says

The [definition and theorem in the paper][paper] agree with [ResidualChain][residual] and [MainTheorem][main]. Over a given field of characteristic $p>0$, one matrix works for a chain with limit at least one, another with limit zero, and chains with arbitrarily small strictly positive limits. Each term must be normal in $H$. Normality in the preceding term alone does not imply this. The paper [separately specifies cofinality][question]. In [Lean][cofinal] this requires that the terms themselves eventually lie inside each normal subgroup of $p$-power index.

The [construction][basis] supplies a free basis of rectangle generators. Its [matrix equation][equation] compares a column at sheet $x$ with a row at $x\gamma_{ab}$. We use exactly this right translation on $Y\backslash H$ even when the set of sheets is no longer a quotient group. Write $\nu(Y)$ for the kernel dimension divided by the number of sheets. Only for normal $Y$ does this invoke the original [quotient definition][quotient] directly.

The [two explicit chains][chains] used below have terms $A_i=N_{i+2}$ and $B_i=N_{i+2}\cap K_{i+2}$, viewed in $H$. Their limits are $L$ and zero. The [source proof for cofinal chains][proof] compares the terms of a cofinal chain with $B_i$. That step applies to $C_n$ here. It cannot give the same conclusion for $Y_n$ when $t>0$, because $C_n\le B_i$ need not imply $Y_n\le B_i$. The result leaves the [question about transcendental limits for normal chains][question] open.

## Three estimates used in the construction

Call $Y$ admissible if the action on $Y\backslash H$ has $p$-group image. This means its core has $p$-power index. Intersections preserve admissibility by taking products of actions. The next three facts are from [the interval construction, Sections 2–4](../../grid-covers/Towers.md#2-monotonicity-and-a-limit-attached-to-a-finite-cover). We give the details needed to see that the new operation can be inserted.

1. **Monotonicity.** For $V\triangleleft U$ of $p$-power index, left translation by $U/V$ commutes with the equations on $V\backslash H$. Kernel vectors fixed by it are precisely lifted solutions on $U\backslash H$. The [fixed-vector inequality][fixed] bounds the dimension upstairs by $[U:V]$ times the dimension downstairs. Hence $\nu(V)\le\nu(U)$. Any nested admissible pair can be refined to such steps of index $p$ by working modulo the smaller subgroup’s core. In a finite $p$-group a proper subgroup is strictly contained in its normalizer, so one can enlarge it by a normal step of index $p$ and repeat.
2. **Stability under sparse changes.** Put $\lambda(Y)=\lim_i\nu(Y\cap A_i)$. Monotonicity gives existence, $\lambda(Y)\le\nu(Y)$ and monotonicity under refinement. Dropping a finite prefix gives $\lambda(Y\cap A_j)=\lambda(Y)$. Suppose each basis permutation changes on at most a fraction $\delta$ of all sheets in a disjoint union of copies of the old action. If the new orbits are isomorphic, the change in $\lambda$ on one new orbit is at most $C\delta$, where $C\ge 1$ bounds the sum of the word lengths in the matrix supports, counted per entry. Indeed a word of length $l$ changes on at most $l\delta$ of the sheets by following the first disagreement, also for inverse letters. Rank subadditivity gives the bound for normalized nullity. Taking the product with $A_i\backslash H$ leaves the fractions unchanged. On the product with $Y\backslash H$ all orbits have a representative $(Y,A_i g)$ with stabilizer $Y\cap A_i$, by normality of $A_i$. Normalized nullity on a union is a weighted average, so the bound passes to $\lambda$.
3. **Small steps toward the zero chain.** From any admissible $V$ one can reach a subgroup of $V\cap B_j$ by normal steps of index $p$ with each decrease of $\lambda$ at most $C/[H:V]$. Resolve the finite $p$-group quotient into successive homomorphisms to $\mathbb F_p$. At a current subgroup $U\le V$, each homomorphism on loops is a sum of signed counts of individual edges outside a spanning tree of its coset graph, with coefficients in $\mathbb F_p$. Impose their kernels separately, skipping trivial restrictions. On the sheets of an intervening subgroup $T\le U$, add the coefficient to a copy index whenever an edge projects to that chosen edge, and subtract on reversal. A nonzero restriction gives a transitive lift of degree $p$. The changed fraction is $[U:T]/[H:T]=1/[H:U]$, even after earlier restrictions. Each step remains admissible since the new image is contained in a group of translations on the fibers extended by the previous image. See [the full construction](../../grid-covers/Towers.md#4-reaching-a-given-low-cover-by-small-steps).

## How to impose one arbitrary quotient on the core

Fix an admissible $Y$, a quotient $\rho:H\to P$ onto a finite $p$-group, and $\delta>0$. We construct $V\le Y$ with

$$
\operatorname{core}_H(V)\le\ker\rho,\qquad
\lambda(V)\ge\lambda(Y)-C\delta.
$$

We can also require $V\le A_i$ for any prescribed minimum depth $i$.

**Choosing a small set of places to record.** Give $P$ a faithful representation by upper unitriangular matrices of size $r$ over $\mathbb F_p$. For instance its regular representation is faithful. In any nonzero quotient space a $p$-group has a nonzero fixed vector, since orbit sizes show that the number of fixed vectors is divisible by $p$ and the zero vector is fixed. Successive choices give a basis with ones on the diagonal and zeros below it.

Take $Q=H/A_i$ as large as needed by increasing $i$, with quotient map $\pi$. Its order tends to infinity since $H$ is infinite and the congruence chain has trivial intersection. Put $U=Y\cap A_i$. The map $U\backslash H\to Q$ has equal fibers. We need a subset $S\subseteq Q$ of density at most $\delta$ such that **every set of at most $b=r-1$ points has a left translate in $S$**.

For $b=0$ take the empty set. Otherwise take a flag $Q=Q_0\ge\cdots\ge Q_b$ with each index at least $b/\delta$, by grouping consecutive steps of an index-$p$ flag. For each $j$ select one $Q_j$ orbit under left multiplication inside every $Q_{j-1}$ orbit on $Q$. Their union $S_j$ has density $1/[Q_{j-1}:Q_j]$. Use $S=\bigcup_j S_j$. To translate a list of at most $b$ points, at step $j$ left multiply all current points by an element of $Q_{j-1}$ sending the current $j$th point into $S_j$. This preserves all earlier memberships, because $Q_{j-1}$ is contained in every earlier $Q_k$. This proves both requirements without assuming $Q$ abelian.

**Recording the products.** Take copies of $U\backslash H$ indexed by $c\in P^{\mathcal P(Q)}$, with one coordinate per subset $B$ of $Q$. For a positive free generator $a$, move the sheet from $x$ to $xa$. If its old projection $q$ belongs to $S\cap B$, replace $c_B$ by $c_B\rho(a)$. Otherwise leave that coordinate alone. For an inverse traversal, test the **destination** of the reverse edge and multiply by the inverse. The free basis makes these choices an action.

The fraction changed for each generator is at most $\delta$, regardless of the number of coordinates. The image is a $p$-group since over each base sheet the fiber permutations are right translations in a finite $p$-group. All components are isomorphic. Each projects onto the transitive base, and simultaneous left multiplication on the labels commutes with every move and is transitive on each fiber. Take $V$ to be the stabilizer of a point over $U$. Then $V\le U$ and estimate 2 gives $\lambda(V)\ge\lambda(U)-C\delta=\lambda(Y)-C\delta$.

**Recovering the full word.** A word $w$ in the core fixes this entire component. Color each letter along its projected path from $1$ by the source of the corresponding positive edge. For any set $T$ of at most $b$ colors choose $z$ with $zT\subseteq S$. Start over $z$ and read coordinate $B=zT$. All edge colors have been left translated by $z$. The coordinate therefore multiplies, in order, exactly the letters whose original colors lie in $T$, evaluated in $P$. The point is fixed, so this product is the identity. Initial labels cancel on the left.

Write each letter matrix as $I+D_j$ with $D_j$ strictly upper triangular. Selecting colors with bits $x_q$ gives the matrix product
$$
\prod_j (I+x_{\mathrm{color}(j)}D_j).
$$
Every product of $r$ strictly upper triangular matrices is zero. Each entry thus has degree at most $r-1$ in the bits, also when a color occurs repeatedly, since $x_q^2=x_q$. Subtract the identity. A multilinear polynomial of degree at most $b$ vanishing on every support of size at most $b$ vanishes everywhere. Indeed evaluation on a support gives the sum of coefficients on its subsets, so induction on support size kills every coefficient. Evaluating at all ones and using faithfulness yields $\rho(w)=1$. This is the normal-core inclusion. [The Lean proof](Transfer.lean) combines the actual free-group action with [Boolean recovery](Boolean.lean), using finite differences for the last step.

## Getting the target and all quotients at once

Enumerate the normal subgroups of $p$-power index as $D_m$ for $m\ge1$. There are only finitely many of each index since $H$ is finitely generated. Start with $Y=H$, so $\lambda(Y)=L>t$. At stage $m$ put $\eta=2^{-m}$.

1. Apply the quotient construction to $P=H/D_m$ at depth $i\ge m$, choosing $C\delta<\lambda(Y)-t$. Increase $i$ enough that $C/[H:A_i]<\eta/3$. Obtain $V\le Y\cap A_i$ with $\lambda(V)>t$ and core inside $D_m$.
2. Set $t'=t+\min((\lambda(V)-t)/2,\eta/3)$. Choose $j$ with $\nu(B_j)<t'$. Use estimate 3 from $V$ until the next step would take $\lambda$ strictly below $t'$. Such a step exists because the final subgroup lies in $B_j$. Stop just before it at $W$. Then $t< t'\le\lambda(W)<t'+\eta/3\le t+2\eta/3$.
3. Replace $Y$ by $W\cap A_s$ for $s$ deep enough that $\nu(W\cap A_s)<\lambda(W)+\eta/3$. The new $\lambda$ is still $\lambda(W)>t$, and the new $\nu$ is below $t+\eta$.

Refine each inclusion into normal steps of index $p$, dropping repetitions. The endpoint estimates squeeze all intervening values by monotonicity. Indices grow without bound since the chosen depths do, and every nonidentity word eventually fixes no sheet because the terms lie in arbitrarily deep normal $A_i$. The cores descend and keep each imposed inclusion, so they are cofinal in precisely the [source sense][cofinal]. Their limit is zero by [the source proof][proof], or just by comparison with each $B_j$. For $t>0$ the subgroups themselves cannot enter every $B_j$.

The same argument works after any prescribed admissible prefix ending at $Y_0$ with $\lambda(Y_0)>t$. For instance the [4,096-sheet example](../../grid-covers/Exact.md) permits every $t<(2L-1)/4096$ with $t\ge0$ in its original setting. To transfer the result to [the matrix over any characteristic-$p$ field][field], first write the finite linear equations in prime-field coordinates. This multiplies dimensions by $[\mathbb F_q:\mathbb F_p]$. Extending the prime field preserves rank by minors. The calculation uses only permutation matrices on the sheets, hence works on irregular actions as well. Scale both limits by the same factor.

## Replay and limits

With Python 3.10 or newer and the [pinned Mathlib environment][setup] built, run from this directory

```sh
review=$PWD
repo=/path/to/crypto-notes
(cd "$repo/notes/000017-index-of-encryption-and-complexity-notes" && lake env sh "$review/replay.sh") > run.log
cmp run.log verified.log
```

The [runner](replay.sh) compiles four files with Lean 4.34.1 in a fresh directory, rejects placeholders and warnings, and checks the [30 axiom reports](expected.log) and both finite logs against the [combined result](verified.log).

* [Local.lean](Local.lean) also checks the simpler additive case. Change a generator on just one departure sheet by adding its charge in an abelian group. The sum of the increments of any word over all departure sheets is its total charge, with no division by the number of sheets. Hence the core has zero charge. [The tests](finite.py) cover 516 lifts, including nonnormal point stabilizers, and two small prime-field versions of the grid equations. In degree one over the five-element field, changing 20 of 625 equations decreases kernel dimension from 80 to 64. See [output](finite.log).
* [Patterns.lean](Patterns.lean) checks the noncommuting action, translation, inverse convention and core implication for small sets. [Boolean.lean](Boolean.lean) proves the degree estimate on entries and recovery for arbitrary lists. [Transfer.lean](Transfer.lean) proves the full inclusion for a subgroup of the indicated stabilizer, given the faithful triangular representation, the surjection onto $Q$ and the translate property of $S$.
* [The nonabelian tests](cofinal.py) use upper unitriangular matrices of size three. They check all singleton and pair translations in three groups of orders 8, 27 and 125. A commutator escapes every singleton test and is detected by a pair. In a separate enumeration all 2,048 image elements give the correct target product, while a single point’s stabilizer has nontrivial image. See [output](cofinal.log).

The representation and flag constructions, the estimates for $\lambda$, the infinite tower and the field transfer are written proofs. The Lean files use Mathlib’s free groups and normal cores. They do not import or reprove the source’s limit theorems. The finite calculations do not extrapolate to the large grid.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L7-L23
[question]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L25
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L17
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L37-L45
[residual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L35-L45
[quotient]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L18-L32
[cofinal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L54-L60
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L22-L31
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L112-L122
[equation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Matrix.lean#L20-L33
[chains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L114-L128
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L124-L129
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L112-L142
[setup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L1-L18
