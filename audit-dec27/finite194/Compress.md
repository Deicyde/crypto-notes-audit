# Note 194 · Detecting a module over a free group in finite dimension

Let $K$ be any field, $F$ a free group on an arbitrary set, and $R=K[F]$. If $M$ is a finitely presented left $R$-module, **each nonzero $x\in M$ survives under some $R$-linear map into a finite-dimensional representation**. For finite $K$ the target itself is finite. The map and the representation may depend on $x$.

This is an auxiliary algebraic result for the comparison between [the paper's chain equivalence][chains] and [the formal homology test][looks]. The [upstream lemma][actual] tests all covers. The finite-dimensional result below concerns the separate question of what could be detected using finite covers. It makes no change to the hypotheses of the original lemma.

## One span retains every specified relation

Use the [finite presentation][fp] to choose generators $v_j$, $j\in J$, and a surjection $f:R^{(J)}\to M$ sending the basis vectors to them. Let $T$ be a finite generating set of $\ker f$ as an $R$-module. For each vector in a finite set $B\subseteq M$ to be preserved, choose a lift through $f$. Adjoin these lifts to $T$ to form $E$. The extra rows prescribe evaluations on $B$. Only $T$ imposes relations.

Write $\rho$ for the action of $F$ on $M$. For every row $z\in E$ expand each coefficient $z_j$ as a finite sum of scalar multiples of group elements. For each such group element $g$, choose a word representing it. Follow its letters on $v_j$ **from right to left** because this is a left action. Take the $K$-span $W$ of all generator vectors and every vector reached after each letter of these walks.

For a free generator $i$ let $a=\rho(i)$ and $U=W\cap a^{-1}W$. Restriction sends $U$ isomorphically to $aU\subseteq W$. Extend it to an automorphism $a'$ of $W$ by matching complementary bases. [Lean checks the construction](Compress.lean#L21-L52) using [the linear extension lemma][extend]. Make these choices independently and apply the [free group universal property][free] to get a representation $\sigma$ on $W$. This is the step that uses freeness.

Whenever a walk takes a positive step $u\mapsto au$ inside $W$, it has $u\in U$, so the new action has the same step. For a negative step $u\mapsto y=a^{-1}u$ inside $W$, we have $y\in U$ and $a'y=u$. Hence $(a')^{-1}u=y$. No independent choice of inverse action is needed. [The word and coefficient proofs](Compress.lean#L54-L102) check both signs and sums over the group algebra. The only agreement required of $a'$ outside the recorded walks is on the same subspace $U$.

Let $g:R^{(J)}\to W_\sigma$ send the original basis to the same generator vectors with the new action. Write $j_W:W\hookrightarrow M$ for the vector-space inclusion. By [simultaneous evaluation of the rows](Compress.lean#L108-L151), $j_Wg(z)=f(z)$ for all $z\in E$. In particular $g$ kills every member of $T$. Since $g$ is $R$-linear, it kills all of $\ker f$. Thus it descends to an $R$-linear $\phi:M\to W_\sigma$ with $\phi f=g$. The lifts in $E$ imply $j_W\phi(x)=x$ for every $x\in B$, hence also on their $K$-span. Only injectivity of $j_W$ is needed to check that the rows vanish. The inclusion need not commute with the group action.

[The descent](Compress.lean#L154-L191) is checked for arbitrary finite $B$. [The final theorems](Compress.lean#L193-L218) need only the original group-ring module structure and finite presentation. They take $B=\{x\}$ and obtain a nonzero image of any specified nonzero element. For finite $K$ the image is a finite module quotient. No assertion that the original module embeds in one finite-dimensional representation is necessary.

## Dimension count

For a chosen word of length $\ell(g)$, the walk visits at most $\ell(g)$ vectors after the starting vector. Thus the construction allows

$$
\dim_K W\le D=|J|+
\sum_{z\in E}\sum_{j\in J}\sum_{g\in\operatorname{supp}(z_j)}\ell(g).
$$

This is an upper bound even when many visits coincide. Identity words may use length zero. To detect a nonzero module without specifying $x$, some generator vector must be nonzero. For that vector choose its basis lift. Then $E$ can be replaced by $T$ in the sum, as the extra row contributes just the identity word. Over a field of $q$ elements this gives at most $q^D$ target vectors. The dimension and cardinality estimates are written counts. The Lean statements prove finite dimension and finiteness over finite fields, without numerical bounds.

## Replay scope

[Compress.lean](Compress.lean) uses Mathlib's [group representation and associated module][rep] and its actual finite-presentation class. It imports no topology from the note. The passage from integral coefficients to fields, restriction to finite-index free subgroups, and conclusions about covering spaces are outside this file.

From this folder with the [pinned Mathlib][pin] in `LEAN_PATH`, run

~~~sh
elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
  -DrelaxedAutoImplicit=false -Dpp.fullNames=true -DwarningAsError=true Compress.lean
~~~

[The log](Compress.log) records nine declarations using only propositional extensionality, classical choice and quotient soundness.

[chains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/complex.tex#L7-L25
[looks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex/LookingFlat.lean#L16-L18
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex.lean#L79-L94
[pin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L11-L13
[fp]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Module/FinitePresentation.lean#L62-L71
[extend]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/LinearAlgebra/FiniteDimensional/Basic.lean#L89-L104
[free]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/GroupTheory/FreeGroup/Basic.lean#L678-L693
[rep]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RepresentationTheory/Basic.lean#L134-L194
