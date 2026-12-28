# Note 193 · Does the exceptional coordinate threaten either main theorem?

**No.** The same local dimensions control both [main results][intro]. The extra quadratic term in the first corner costs some functions in the paper's count. A change of coordinates removes this cost while keeping the group, its edges, its cover and the cochain fixed. The revised Lean proof gives

$$
M+D\ \ge\ \frac{1007090179}{8589934592}N
\ >\ \frac{119}{1024}N\ >\ \frac{N}{9}\qquad(N>0).
$$

This is a robustness check. The [original count][count] already suffices. We found no main-theorem defect and no need to change the source.

## The coordinate that matters

At a type-12 vertex take $x=x_1$, $y=x_2$ and $w=z_1+x\bar y$. The [fourth entry][table] is $w_4=z_4+x^2\bar y$. Using weight one on this entry would be wrong. For example, on the row with $y=1$ and $z_4=0$, it is $x^2$. The consequence reaches the membership test. With $m=32768$, the monomial $x^{m-2}w_4$ would pass a weight-one budget, yet on that row it equals $x^m$. If a polynomial of degree below $m$ agreed with it everywhere, their nonzero difference of degree $m$ would have $65536$ roots. [Upstream Lean][edge] charges the full degree and excludes this monomial. This is a counterexample only to the shortcut.

Instead use $s=w_4+xw=z_4+xz_1$ in characteristic two. It is affine on a row and constant on a column. The conjugate factor remains $\bar z_4$, whose column degree is still at most one. [Shear.lean](Shear.lean) checks these identities using the original `page` operations at all three corners.

The [original independence proof][ind] allows shifts depending on $x,y$. Our new shift also depends on $z_1$. Simply invoking that lemma with this shift would leave a gap. [Triangular.lean](Triangular.lean) instead evaluates the distinguished coordinate first. After fixing it, the remaining shifts are constants and the original independent one-variable families apply. The argument works for every vertex by the [actual coordinate bijection][coord]. This proves independence of the products even though two factors now share a coordinate.

The reflected digits sum to $Q-1$, so retaining that value in the [degree count][reflect] and multiplying the two bounds gives a fraction at least $(q-r(Q-1))^2/(4q^2)$, with $r=2$ at type 12 and $r=1$ elsewhere. Here $q=65536$, $Q=256$. The [two-sided dimension analysis](Links.md) then uses linear combinations of additional monomials to push the guaranteed fraction of errors to $257949793/2147483648$, just over 12%. Its upper bound of $7969/65536$ applies to the coefficient obtainable from these local dimensions alone. Both further estimates are handwritten.

## Where the inequality is used

For $N$ triangle lifts, $M$ counts those that fail to close and $D$ counts lamp disagreements. A single lift can contribute to both. The [lower bound][lower] on twice the global dimension is $(\sum\rho-1/2)N-M$. The [upper bound][upper] is $N/8+D$. Subtracting gives the displayed bound. In the revised proof `audit_errors` implies the unchanged statement of [`many_errors`][common] by integer arithmetic.

* **Finite covers.** The [true-cover proof][cover] chooses a point in a nonempty cover. Its fiber contains that point, so the number of sheets is positive. All lifts close. Their bijection with the triangles of the cover preserves the discrepancy count, giving the strict inequality in [Theorem 1.2][complex]. The [formal dimension statement][dim] permits zero sheets. The homogeneous inequality is then $0\le0$, and this case never enters the strict conclusion.
* **Approximate actions.** With too few fixed points, the [pairing proof][pairs] gets a nonempty sheet set and at most $5N/99$ distinct failures. Even counting each twice gives $10N/99<N/9$. [The two group arguments][group] use this contradiction on the finite quotient by a normal core and on the finite multiplication table, respectively. The latter also needs the independent proof that the marked element is nonidentity. [Theorem 1.1][main] supplies that input separately.

The [three-switch test](Lamps.md) and [alternative permutation argument](Actions.md) examine those conclusions by different methods. Neither is required by the Lean replay.

## What was checked

[The collector](collect.py) reads 27 note modules and 16 shared modules from commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`. It groups them with their imports in dependency order, enclosing bodies in sections. Polynomial arguments precede the construction to keep the complex named `X` out of the polynomial notation. In the second run it changes only the four files in `VertexCount/`, `VertexCount.lean` and `CoverCount.lean`. Both consumers are unchanged.

[The trace](Trace.lean) follows declaration values within the note namespace. It reports selected dependencies of the dimension theorem, the finite-cover estimate and the two group conclusions. The [original](Original.log) and [revised](Revised.log) logs include 35 and 37 axiom checks. The trace tests actual use of these lemmas. It is not an exhaustive dependency list. This grouped replay stops at the inputs to `Main.lean`. We read the final assembly and did not rebuild its separate metric, extension or hyperbolicity proofs here.

We used the [project's Lean settings][lake]. Both runs warn that [one simplifier instruction][simp] tries to remove a rule that is already absent. Making warnings fatal would stop the build there. The instruction leaves the simplifier unchanged. Across the two runs, 24 selected dependencies occur under every root. All 72 axiom checks report only standard axioms.

With Python 3.10+, Lean 4.34.1 and an absolute `LEAN_PATH` for the [pinned Mathlib and its dependencies][lake], run from this directory

~~~sh
sh replay.sh /path/to/crypto-notes
~~~

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/intro.tex#L13-L27
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L4-L11
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/vertex.tex#L27-L46
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/VertexCount/Monomials.lean#L35-L84
[ind]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/VertexCount/Independence.lean#L57-L77
[coord]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/VertexCount/Monomials.lean#L89-L126
[reflect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/VertexCount/Exponents.lean#L30-L50
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CoverCount/LowerBound.lean#L96-L115
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CoverCount/UpperBound.lean#L75-L89
[common]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CoverCount.lean#L20-L30
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/TrueCovers.lean#L97-L119
[complex]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Main.lean#L76-L85
[dim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Statements.lean#L94-L101
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations.lean#L19-L55
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations.lean#L60-L116
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Main.lean#L21-L30
[lake]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L5-L13
[simp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations/Pairs.lean#L99-L105
