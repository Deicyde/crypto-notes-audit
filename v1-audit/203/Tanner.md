# Note 203 · Does the regular graph really expand at the first two code degrees?

**Yes.** In every [regular graph of the theorem][statement] with a nonempty local-rate interval, at least **one thirtieth** of the incidences of any nonempty set of at most half the vertices cross to its complement. This holds for every extension and every allowed generator. It uses the group action as well as the formal inequality. At degrees 9 and 16 that distinction matters.

The [paper][intro] gives a code bound and identifies a simple regular graph with the same guarantees. The [formal description][statement] calls the latter an expander. We checked that this also holds in the usual sense of a uniform lower bound on conductance. In particular, the small degrees cannot supply a counterexample to that reading on any input admitting a rate. The [distance proof][distance] itself only needs the stated density estimate.

## A control that passes all the density tests

Write $q=h^2$. In a regular graph let $a$ be the fraction of vertices in a set $S$, $e$ the fraction of edges internal to it, and $t=|\partial S|/(q|S|)$ the fraction of incidences leaving it. Thus $e=a(1-t)$. Lean's [definition of expansion][definition] and [Theorem 4.1][expand] give

$$
e\le a^2+(2/h)a,\qquad t\ge 1-a-2/h.
$$

At $a=1/2$ this gives no positive lower bound for $h=3,4$. At $h\ge5$ it already gives $t\ge1/10$ throughout $0<a\le1/2$. At $h=2$ every regular graph meets the numerical test, and the local-rate interval $2/h<\rho\le1$ is empty. We make no claim about uniform conductance for the degree-four graph family.

For $q=9,16$, take two disjoint copies of $K_{q,q}$. Delete one edge in each and exchange their right endpoints. The graph is connected, simple, bipartite and $q$-regular. On a set of $s$ vertices the internal edge count $I$ satisfies $4I\le s^2$ by bipartiteness and $2I\le qs$ by regularity. Averaging the bounds on $2I$ gives

$$
2I\le s^2/4+qs/2\le s^2/4+2hs.
$$

This is exactly the formal test on $4q$ vertices. Yet the cut between the two copies has $t=1/q^2$, equal to $1/81$ or $1/256$. These controls disprove the proposed **numerical** inference of $1/30$ using only those properties. They do not come from the specified matrices.

## The extra information on the actual graphs

Write $G=\mathrm{SL}_2(K)$. The [two step families][steps] give subgroups of order $q$ consisting of upper and lower unitriangular matrices. The power map permutes the field. By the [vertex definition][definition] the endpoints of the edge $g$ are the two cosets $gU_0,gU_1$. Left translation acts transitively on each part and on the edges. This is the graph used by the [formal proof][proof].

Let $a_i$ be the density in part $i$, $a=(a_0+a_1)/2$, $d=(a_0-a_1)/2$ and $m=(a_0^2+a_1^2)/2=a^2+d^2$. An edge sampled uniformly sees membership probabilities $a_0,a_1$, and its endpoints disagree with probability $b=2at$. Thus $|d|\le at$. If $t<1/30$, the original inequality forces $a>3/10$, and $m\le(901/900)a^2$.

### The base field

If $K=F$, each $U_i$ is the entire corresponding unipotent subgroup. Every element of $G$ is a product in $U_0U_1U_0U_1$, and also in $U_1U_0U_1U_0$ by swapping coordinates. In fact for a matrix with entries $A,B,C,D$ in row order and $C\ne0$, take the upper, lower and upper parameters $(A-1)/C,C,(D-1)/C$. The determinant forces the remaining entry. If $C=0$, first multiply on the right by the lower matrix of parameter one, then undo it at the end.

Pull the two vertex indicators back to functions $f_i$ on the edges. Their mean absolute difference is $b$. Right multiplication by $U_i$ preserves $f_i$ and hence changes the other indicator by at most $2b$ in mean absolute difference. By the four factors, right multiplication by any fixed group element changes $f_i$ by at most $4b$. Averaging over that element gives $2a_i(1-a_i)\le4b$. Averaging over the parts now gives $a-m\le2b=4at$. This contradicts $m\le(901/900)a^2$ for $a\le1/2$ and $t<1/30$.

### Proper extensions

Here $|K|\ge81$. For a uniform $g\in G$ let $X$ be the vertex density and $Y$ the internal edge density of $S\cap gS$. Transitivity gives $\mathbb E X=m$ and $\mathbb E Y=e^2$. We claim

$$
\operatorname{Var}(X)\le (a-m)^2/40.
$$

Subtract the mean on each part from the indicator of $S$ to obtain a vector $f$, using the uniform probability measure on vertices for the inner product. Then $X-m=\langle f,gf\rangle$ and $\|f\|^2=a-m$. The positive operator $T=\mathbb E_g(gf)(gf)^*$ commutes with the action. Its trace is $a-m$ and $\operatorname{tr}(T^2)=\mathbb E_{g,k}|\langle gf,kf\rangle|^2=\operatorname{Var}(X)$ for independent uniform translates.

Every nonzero eigenvalue of $T$ has multiplicity at least 40. Indeed its complex eigenspace is orthogonal to functions constant on each part, so cannot be a trivial representation. The full upper unipotent group over $K$ must act nontrivially, since its conjugates include the lower subgroup and together they generate $G$ by the same factorization. Commuting unitary operators can be simultaneously diagonalized, giving a nontrivial additive character $\chi$ of $K$ in the eigenspace. Conjugating by $\operatorname{diag}(r,r^{-1})$ gives the characters $x\mapsto\chi(r^2x)$ for all $r\ne0$. Distinct squares give distinct characters, since multiplication by their difference is surjective. There are at least $(|K|-1)/2\ge40$ such characters, and their eigenvectors are independent. Each eigenvalue is therefore at most $\operatorname{tr}(T)/40$, proving the variance bound.

Apply the original density inequality to every intersection, including the empty one for which both sides are zero. This yields

$$
a^2(1-t)^2=e^2\le m^2+(2/3)m+(a-m)^2/40.
$$

Under the proposed failure $t<1/30$, we have $3a/10\le m\le901a/1800$ and $m\le901a^2/900$. Dividing by $a^2$ would give

$$
(29/30)^2 < (901/1800)^2 + (2/3)(901/900) + (7/10)^2/40,
$$

which is false. This finishes the check. The argument applies to the regular graph in the footnote, independently of the [parallel edges and exceptional positions](../../audit-dec27/regular203/README.md) on the projective line.

## Evidence and limits

[Conductance.lean](Conductance.lean) verifies the control inequality, the determinant calculation, the trace estimate given multiplicities, the average over intersections given the two means and variance bound, and the final numerical deduction in both cases. The [nine reports](Conductance.log) use only standard Lean axioms. The group action, representation argument and identification of the moments above are written proofs. This is not an upstream rebuild.

[crossing.py](crossing.py) checks every profile of a subset in the switched graphs, using the four block counts and the four distinguished endpoint bits. It reconstructs the regular graphs over the two base fields, checks the step subgroups for every allowed generator, verifies the factorizations of all 720 and 4,080 matrices respectively, and checks all 80 nontrivial characters at the smallest proper extension size. See the [exact results](crossing.log). Run with Python 3.10 or later and Lean 4.34.1 with the pinned Mathlib on the search path.

~~~sh
python3 -I -B crossing.py | diff -u crossing.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Conductance.lean | diff -u Conductance.log -
~~~

[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L26-L40
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/intro.tex#L13-L21
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/distance.tex#L40-L46
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L81-L104
[expand]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L110-L116
[steps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L145-L157
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line.lean#L50-L57
