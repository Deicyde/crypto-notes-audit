# Note 159 · Is half the rank always attainable over two elements?

**No. The 49% result cannot be raised to 50% with any polynomial circuit budget.** Under exactly the [size hypothesis for the published 50% upper bound][front], a linear test can force **strictly less** than half the target rank on every circuit of that size. The [49% lower bound][lower] and [Theorem 8.5][paper] survive. The latter retains a factor $(1-\delta)^2$ in addition to $1-a/q$.

This distinction matters for the actual [definition of exclusion][def], which requires a strict inequality on every easy polynomial. The [published diagonal test][sharp] gives equality at every point independent of the target. We checked the endpoint by changing the test, keeping the size hypothesis and even allowing outputs of arbitrary degree.

## Six diagonal entries suffice in a concrete case

Take $n=10,d=4,s=3$. The room condition is $715>450$. Let the target be $t=x_1^4+\cdots+x_5^4$ over $\mathbb F_2$. Read the five displayed coefficients and their sum on the diagonal of a six-by-six matrix.

At least two multiplication gates are needed to reach degree four. With at most one addition or subtraction, any nonzero intermediate polynomial has pure fourth powers on at most two variables. Indeed, before the sole sum each wire is a monomial or zero. After the sum all monomials come from products of these two terms and common monomial factors. A pure power can only use a single variable throughout the product. Thus the rank is at most two, including the parity entry, versus six at the target.

The best possible ratio for this target and budget is **exactly one third**. The target is the sum of $(x_1+x_2)^4,(x_3+x_4)^4,x_5^4$, each computed in three gates or fewer. Subadditivity forces one to have at least a third of the target rank under every linear test.

## Exact criterion for linear tests

Let $t\ne0$ be a target in a finite-dimensional space over $\mathbb F_q$. Let $E$ be the easy vectors. Represent each nonzero direction in $E$ just once, since rescaling does not affect linear rank. If the target direction occurs, separation is impossible. Otherwise, **strict separation below $1-1/q$ is possible exactly when every two-dimensional subspace containing $t$ misses at least one of its other $q$ directions**.

* If all $q$ directions are present in one such plane, write them as $v+ct$ for $c\in\mathbb F_q$. Take a minor of order $R$ nonzero at $t$, where $R$ is the target rank. Evaluated at $v+ct$, its determinant has degree $R$ with nonzero leading coefficient. Each loss in rank costs at least that much root multiplicity by the [minor argument][minor]. Total loss is at most $R$, so at least one easy direction reaches the fraction $1-1/q$.
* Conversely, for each represented direction $x$ take one diagonal block consisting of **all** linear functionals $\lambda$ with $\lambda(t)=1$ and $\lambda(x)=0$. In dimension $h$ each block has $q^{h-2}$ entries. At a represented $y$, its own block vanishes. Every other block from the plane spanned by $t,y$ gives full rank. Outside the plane, $\lambda(y)$ is uniform by extending the independent triple to a basis. If $m$ directions from this plane are represented and $R$ is the full target rank, then
$$
q\operatorname{rank}N(y)=(q-1)R-(q-m)q^{h-2}.
$$
This is strictly below $(q-1)R$ whenever $m<q$. If there are no represented directions, one functional taking value one at $t$ suffices.

In particular, over two elements with $0\in E$, the exact obstruction is **$t\in E+E$**. [Strict.lean](Strict.lean) proves strict separation in the other case, given that no pair spans the target. It pairs each nonzero diagonal entry at an easy input with a distinct zero by translation in the dual space. The input's own block leaves a zero unmatched.

## At the published circuit sizes

Let $B=n+s+2$ and $h=\binom{n+d-1}d>2B^2$ as in [the circuit statement][room]. Project all size-at-most-$s$ outputs to their degree-$d$ coefficient vectors $E$. This includes zero. The [actual gates][gates] have two ordered operands and three possible operations. Pad shorter circuits with ignored gates. With $u=q+n+s$,

$$
|E|\le 3^s u^{2s+1},\qquad q|E|\le q^{B^2}.
$$

Indeed $n\ge2$, so $B\ge4$ and $s\le B-4$. We have $u\le qB/2\le q^{B/2}$ using $B\le 2^{B/2}$ for integers $B\ge4$. The exponent is at most $1+2s+B(2s+1)/2<B^2$. All pair spans together contain at most $q^2|E|^2<q^h$ vectors. Choose a target outside them and read its coordinates as a form, as in the [upstream construction][form].

The blocks above now work for **every** $1\le a<q$. Replace each entry by $\prod_{c\in A}(\lambda(f)-c)$ for a set $A$ of $a$ elements containing zero and omitting one. At each nonzero easy vector its own block vanishes and every other block retains exactly $1-a/q$, by independence. The target retains everything. The zero-only case uses a single entry of the same kind. Thus the [formal exclusion result][room] extends to gap $a/q$ itself. Taking $n=d$ growing makes $h$ exponential, so this applies to every polynomial size budget eventually. The test matrices may be very large. There is no uniform positive improvement to the gap derived here.

## Check with constant terms allowed

For $h\ge1$, if **all** points except $t$ are competitors and entries may have constant terms, the optimal ratio is
$$
1-\frac{a q^{h-1}}{q^h-1}.
$$
The [grid average][grid] at the target, after subtracting its rank and averaging over the other points, gives this lower bound. For equality use every nonzero functional $\lambda$ once and diagonal entries $\prod_{c\in A}(\lambda(f-t)-c)$ with $a$ **nonzero** roots. Each root occurs $q^{h-1}$ times at each competitor. This separate calculation allows a nonzero test at the origin. It would not by itself settle the homogeneous linear question.

## Checks and limits

[The checker](endpoint.py) exhausts the represented direction sets for four small spaces and tests the translated construction on every point for all allowed degrees there. It also enumerates 362,880 sequences of three gates after projection onto the five pure powers, identifying addition with subtraction, commuting operands and merging inputs that vanish on all five axes. It retains lower degrees throughout the computation. See [the counts](endpoint.log). The size estimate, arbitrary-field criterion and applications are written arguments. The [Lean log](Strict.log) covers the binary rank construction only. We did not rebuild the upstream development.

~~~sh
python3 -B endpoint.py | diff -u endpoint.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Strict.lean | diff -u Strict.log -
~~~

Use Lean 4.34.1 with the matching Mathlib on LEAN_PATH.

[front]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L45-L58
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/FrontPage.lean#L108-L127
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L41-L49
[sharp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Sharp.lean#L48-L67
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Grid.lean#L44-L55
[room]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L251-L263
[form]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Size.lean#L133-L151
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Grid.lean#L59-L75
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/ArithCircuit.lean#L16-L46
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/limits.tex#L69-L80
