# Note 159 · How many easy forms can be chosen before the rank test?

**Theorem 1.1 passes this check.** The order of choices matters. Given any one proposed form, a one-entry matrix can give it rank zero and give another form rank one. But a **finite set of forms can be fixed before all the matrices**, retaining the exact width and rank fraction of the theorem. Even one fixed probability distribution on this set works in expectation. The required set can be large. For binary quadratics, linear tests with constants, and a target of half the maximum rank, *any five* proposed forms can all fail on the same matrix.

This is an additional consequence of the proof, with a lower bound on the number of choices. It adds no specification defect. The [previous test](../../v1-audit/159/README.md) concerned whether an arbitrary sampler can be taken back to a finite field. Here the field is infinite throughout, and we use the actual program parameters.

## What Theorem 1.1 requires

Fix an infinite field $F$, $n\ge1$, $d\ge2$, an integer $a\ge1$ and $0<\delta<1$. Write $S_d$ for the space of degree-$d$ forms in $n$ variables and $W=96\kappa n d^6$ for the width in [the paper][paper]. Here $\kappa=4(a/\delta)^2$ in characteristic zero or characteristic at least $2a/\delta$, and $64(a/\delta)^4$ otherwise. For **each** matrix $N$ of any finite size with entries of degree at most $a$ in the coefficients, [the Lean statement][main] requires **one** form of width at most $W$ attaining rank at least $(1-\delta)R(N)$, where $R(N)$ is the maximum over $S_d$.

* [Lean compares with every target][defs] after choosing the form. Ranks are bounded integers and the zero form exists, so this is equivalent to comparing with a maximum. The extra monomial coordinates are all zero on $S_d$. Setting them to zero cannot raise degree. Constants are allowed in the tests. In particular, the one-entry test $[c-c(f)]$ for any degree-$d$ coefficient coordinate $c$ defeats a proposed universal form $f$.
* [Lean takes an entry of a square matrix product][width]. Retaining the selected row of the first factor and the selected column of the last gives the paper's convention. Conversely, pad every intermediate space to the largest width with zeroes, putting the endpoint row and column first. Neither conversion changes width. The two endpoints are separate since $d\ge2$.
* [The proof][program] starts with forms of width $32nd^6$ and linear rank ratio at most $v=3$. [Amplification][amp] takes at most $\lfloor\kappa v\rfloor$ summands. Their widths add. The [change of coordinates and passage back to forms][cone] preserve these bounds. The construction uses the matrix to choose a witness.

[Corollary 8.4][random] does fix a distribution before the matrix. For the program's independent edge coefficients drawn uniformly from a set of size $L$, [Lean gives][rand] $(1-\delta)(1-ad/L)R(N)$ in expectation. That inequality by itself leaves a loss for each finite $L$. Reducing $\delta$ in the theorem increases the allowed width and can even change the branch of $\kappa$ at characteristic $2a/\delta$.

## Recovering the full fraction at the same width

The following argument improves the intermediate rank fraction to $1-19\delta/20$ **using the original $\kappa$**. We keep [the paper's potential][greedy] and use both its upper and lower bounds to estimate the gain.

Put $x=2a/\delta$, $J=\lceil x\rceil-1$, $K=\kappa v$. Then $J<x\le J+1$, $K\ge x^2>4$. Take [a square minor][minor] of size $R=R(N)>0$ invertible at a maximizing point. The zero-rank case needs no argument. For the descent, ranks and deficits refer to this minor. At the current form $f$, restrict the minor to $f+t\xi$ with independent indeterminates $\xi$ as direction coordinates. Write $D_j$ for the dimension of its kernel modulo $t^j$ over the field $F(\xi)$, and set

$$P=\sum_{j=1}^J D_j,\qquad B=JaR.$$

The exponents are the powers of $t$ in the Smith normal form over $F(\xi)[[t]]$. Let $T$ count the exponents at least $J+1$ and $s$ those from $1$ to $J$. The [kernel inequalities][jets] give $R\le\operatorname{rank}N(f)+s+T$, $D_{J+1}\le aR$, and $D_{j+1}\ge D_j+T$ for $0\le j\le J$, since the spaces of initial values decrease with $j$. Thus

$$jT\le D_j\le aR-(J+1-j)T,\qquad
\frac{J(J+1)}2T\le\min(P,B-P).$$

In particular $T\le\delta R/2$ always, and $T\le\delta R/3$ when $P$ lies outside $[B/3,2B/3]$. The second inequality follows by substituting $B/3$ for the minimum and using $J+1\ge x$. This is the extra information provided by [the same sum of deficits][potential].

Choose a cone element giving the largest one-step drop $\gamma$ in $P$. A minimum of the next integer deficit exists and zero is an available direction. [The formal progress bound][gain] gives $s x^2\le K\gamma$, including at the characteristic boundary. While the rank is below $(1-19\delta/20)R$, we have $s+T>19\delta R/20$. Consequently, for $u=\delta R x^2/(60K)$,

* every such step drops $P$ by more than $27u$,
* outside the middle interval it drops $P$ by more than $37u$.

Suppose the first $b=\lfloor K\rfloor+1$ states, starting at zero, all miss the rank threshold. We may take $b$ steps since each starting state uses at most $\lfloor K\rfloor$ summands. The last endpoint need only have nonnegative deficit. Now $B/u=30KJ/x<30b$. Track the integer

$$z=\left\lfloor(P-B/3)/u\right\rfloor,\qquad -10b\le z\le20b.$$

It drops by at least 27 each step, and by at least 37 when $z<0$ or $z\ge10b$. In the latter case $10bu>B/3$, so $P>2B/3$. The quantity

$$27z+10\min(\max(z+27,0),10b+27)$$

drops by at least $999=27\cdot37$ each step. In the middle integer interval the clipped term drops by at least 27, and elsewhere it cannot increase. Its entire weighted expression has range at most $910b+270<999b$ since $b\ge5$. This contradicts $b$ steps. The successful state therefore fits the original sum and width bounds. Rank of the full matrix is at least rank of the minor.

Finally, choose the integer width $w=\lfloor W\rfloor$ and any $L\ge\lceil20ad/\delta\rceil$ distinct field elements. Use [the original independent program parameters][params] on that grid. Every output is easy, the successful state has some parameter realization over $F$, and the composed matrix has degree at most $ad$. [Lemma 8.3][grid] applied at that realization gives

$$\mathbb E\,\operatorname{rank}N(f)\ge (1-ad/L)(1-19\delta/20)R(N)\ge (1-\delta)R(N).$$

The same law on at most $L^{ndw^2}$ forms works for **all** matrices, even of unbounded size. Each matrix has a successful form in the support. The successful form can change with the matrix. The law is uniform on seeds and may give unequal weights to distinct forms.

### Does choosing the best form offer more than a fixed distribution?

For any fixed finite nonempty candidate set, the two guarantees are equivalent when the tests include matrices of every size. One direction follows by taking the best candidate. For the other, suppose each matrix has some successful candidate. Take finitely many tests with positive maxima $R_i$. One point in the whole space attains all their maxima, since a product of witnessing minors is a nonzero polynomial over an infinite field. Thus the maximum of a block diagonal collection of copies of these tests is the sum of their maxima, counting copies.

For any rational probability vector $p$, take integer copy counts proportional to $p_i/R_i$. The assumed best-candidate bound for the block matrix gives some candidate whose $p$-weighted average of the individual rank fractions is at least $1-\delta$. Continuity of the maximum over finitely many candidates extends this to real $p$. Finite minimax now gives one distribution on the candidates meeting the bound in expectation for each of the finitely many tests. Each test imposes a closed constraint on the compact probability simplex. Every finite collection is feasible, hence they are all feasible together. Rank-zero tests impose nothing. This equivalence uses the unbounded matrix sizes permitted in [the specification][defs].

## Why a small set can fail

Let $h=\dim S_d=\binom{n+d-1}{d}$ and $H=\binom{h+a}{a}$, the dimension of all coefficient polynomials of degree at most $a$. Fix any $m\ge1$ proposed forms and put $r=\min(m,H-1)$. Make an $m\times m$ diagonal matrix. For diagonal entry $i$, choose a nonzero coefficient polynomial vanishing at the $r$ candidates starting at $i$ in cyclic order. These are at most $r<H$ homogeneous linear constraints on its coefficients. The product of the entries is a nonzero polynomial and has a nonzero evaluation over the infinite field, so the maximum rank is $m$.

Every candidate kills at least $r$ diagonal entries. Even choosing the best candidate after seeing the matrix guarantees at most $m-r$ on this test. Hence a universal set must have

$$m\ge\left\lceil\frac{H-1}{\delta}\right\rceil.$$

This applies with no restriction on candidate width. For $n=1$ it is tight. Use $m$ distinct scalar multiples of $x^d$, each of width one. The matrix entries then have degree at most $a$ in the scalar. Lemma 8.3 gives the uniform distribution a fraction at least $\max(0,1-a/m)$, matching the obstruction even for the best choice.

For the opening example, $n=d=2$, $a=1$, $\delta=1/2$ give $H=4$ and $m\ge6$. For a concrete test on five candidates, take coefficients $(t,t^2,t^3)$ for $t=0,1,2,3,4$ over the rationals. Expand each cubic with roots at three cyclically consecutive values and replace $t,t^2,t^3$ by the three coefficient coordinates. These are affine-linear entries. The five candidates all have rank 2, whereas $t=5$ gives rank 5. This illustrates the obstruction. No sufficiency claim for six candidates in this example is needed.

## Reproduction and limits

Run from this directory with Lean 4.34.1 available through elan.

~~~sh
sh replay.sh
~~~

[Boundary.lean](Boundary.lean) uses only Std. It proves the two deficit inequalities from the common increment and endpoint assumptions, the integer descent contradiction, the two cyclic incidence claims, and the five-entry example by exact integer evaluation. [The runner](replay.sh) checks [eight axiom reports](expected.log). The transfer from the pinned source lemmas, real rescaling and flooring, polynomial dimension and minimax arguments, and use of the grid estimate are written proofs. This check does not import the upstream development or recompile Theorem 1.1.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/intro.tex#L9-L30
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L83-L86
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L23-L54
[width]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L93-L105
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Programs.lean#L103-L132
[amp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/amplify.tex#L5-L7
[cone]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Amplification.lean#L133-L179
[random]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/limits.tex#L57-L67
[rand]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L227-L233
[greedy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/amplify.tex#L13-L45
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Amplification.lean#L116-L128
[jets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Amplification/Exponents.lean#L84-L154
[potential]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Amplification/Progress.lean#L25-L27
[gain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Amplification.lean#L72-L96
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Programs.lean#L29-L54
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Grid.lean#L59-L75
