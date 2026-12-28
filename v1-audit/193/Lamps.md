# Note 193 · Three simultaneous switches

**No failure of [Theorem 1.2][main] in this family.** On the actual base complex, allow the first two edge types completely arbitrary bits. On type 3 allow an arbitrary function of four field coordinates plus any fixed bilinear interaction of the other two over $\mathbb F_2$. Allowing the endpoint terms described below includes every fixed Boolean polynomial of degree at most two in those last two coordinates. The disagreement fraction is at least $1/8-1/q$ for $q=65536$. Whenever any coefficient $a_j$ outside indices 8 and 9 in the trace representation below is nonzero, the bound strengthens to **at least $1/8-2/q^2$**. The estimate is independent of the paper's dimension count.

## Coordinates and comparison

Use the [right action][law], [cosets][edges] and [lamp][lamp]. Set $x=x_1$, $y=\bar x_2$, $t=x_3$, $u=z_1$, $v=z_4$. Write

$$
r=\bar z_2,\quad s=z_3+t\bar x,\quad S=r+ty,\quad T=s+t\bar x.
$$

Here $\bar I$ denotes the image of the half-set $I$ under conjugation. All sums of bits are modulo two. The type-3 switch is

$$
h_0(x,y,u,v)+B(S,T),
$$

where $B$ is any bilinear form over $\mathbb F_2$. One may freely add functions of $(y,u,v,S)$ or $(x,u+xy,v+x^2y,T)$, since these are also constant on type 1 or 2 respectively and can be absorbed there. This accounts for the pure quadratic and linear terms in $S$ or $T$.

Each fixed $(t,r,s)$ is one [12-link][links]. The two arbitrary switches there are a sum of functions of $(y,u,v)$ and $(x,u+xy,v+x^2y)$. Call such a sum an endpoint sum. The mixed term expands to $B(ty,t\bar x)$ plus an endpoint sum. Thus the error bit on this link, modulo endpoint sums, is

$$
h_0(x,y,u,v)+[t\in I]H(x,y)+B_t(x,y),\qquad
H=[x\in I][y\in\bar I],\quad B_t=B(ty,t\bar x).
$$

Pair two $t$ values using identical $(r,s,x,y,u,v)$. This pairs triangles bijectively, without needing them to share an edge. The fraction of errors across the two links is at least half the mean XOR of their error bits. The unknown $h_0$ cancels.

## The rank test

Represent $B(U,V)=\operatorname{Tr}(U\sum_{j=0}^{15} a_j V^{2^j})$ using the absolute trace. The trace pairing is nondegenerate. Linearized polynomials give all binary linear maps by dimension and the root bound. Thus

$$
B_t(x,y)=\operatorname{Tr}\left(y\sum_j a_j t^{1+2^j}x^{2^{j+8}}\right)
$$

with Frobenius indices modulo 16. Phases $\operatorname{Tr}(y(bx+cx^2))$ are endpoint sums by adding $\operatorname{Tr}(bu+cv)$ to its shifted copy. They affect only indices 8 and 9.

* If only these indices occur, match each marked $t$ to an unmarked one. The paired error is $H$ plus an endpoint sum. The [previous link estimate](Review.md#independent-lower-bound-for-any-two-types) gives mismatch at least $1/4-2/q$ on the pair XOR, hence $1/8-1/q$ overall.
* Otherwise pair **within** each half. The $H$ term cancels too. Let $D=B_t+B_{t'}$. If every addition of a phase above leaves binary rank at least two, the paired XOR has mismatch at least $1/4$.

For the second assertion, expand the two endpoint signs in normalized Fourier series in $u,v$. Averaging pairs equal frequencies $(b,c)$ and inserts exactly the phase above. For a binary bilinear form $M$ of rank $k$, the normalized matrix with kernel $(-1)^{M(x,y)}$ has operator norm $2^{-k/2}$ on uniform $L^2$. Its row Gram operator averages with weight $1/q$ over rows in the same coset of the left kernel, of size $q/2^k$. Hence every frequency contributes at most half the product of the two coefficient norms. Sum by Cauchy–Schwarz and Parseval to get correlation at most $1/2$. If the minimum rank is one, absorb the minimizing phase. A rank-one form is a product of two nonzero linear bits, each balanced. The previous link estimate applies unchanged to these two possibly different halves, giving $1/4-2/q$ instead.

## Why a good pairing exists

Suppose some $a_j\ne0$ off indices 8 and 9. For fixed nonzero $t$, rank zero after phase adjustment forces $(t')^{1+2^j}=t^{1+2^j}$. This gives at most 17 partners by the gcd with $q-1$. Rank one requires all 14 unaffected coefficients to be nonzero, since a nonzero rank-one map has the form $c\operatorname{Tr}(dx)$ for $c,d\ne0$. If any of the 14 coefficients $a_j$ vanish, rank one is impossible.

Otherwise put $b_j=a_j(t^{1+2^j}+(t')^{1+2^j})$. Three consecutive coefficients of a rank-one map require $b_1^3=b_0^2 b_2$. This polynomial in $t'$ has degree at most nine and is nonzero. At $t'=t$ the two sides have vanishing orders three and five respectively, since $t\ne0$. Thus there are at most nine further partners to avoid.

Pair zero with any nonzero member of its own half. For such a pair $(0,t')$, the coefficient $a_j(t')^{1+2^j}$ at the chosen index outside 8 and 9 remains nonzero under every phase adjustment. Therefore this pair cannot have minimum rank zero. In each remaining even set of size $n\ge32766$, bisect arbitrarily. Across the bisection each vertex has at least $n/2-26$ good neighbors, more than half the opposite side. Hall's condition follows since small nonempty subsets already see half and larger ones see everyone. Use a perfect matching. Only the pair containing zero can incur the $1/q$ loss after halving the XOR estimate, and it has weight $2/q$.

**A larger margin in sparse cases.** Suppose some coefficient outside indices 8 and 9 is nonzero but $m$ consecutive indices outside $\{8,9\}$ have zero coefficients. Every adjusted difference in the matching is nonzero and retains those zeros, including the pair containing zero. Precomposing its linear map with a Frobenius power rotates those zeros into the highest $m$ positions, so the resulting polynomial has degree at most $2^{15-m}$. The root bound gives kernel dimension at most $15-m$, hence rank at least $m+1$. The same operator estimate gives disagreement at least $(1-2^{-(m+1)/2})/4$. For instance, $B(U,V)=\operatorname{Tr}(UV)$ has zeros at indices 1 through 7, forcing at least $15/64$ disagreement. That particular interaction makes the result worse than doing nothing, even after optimizing the other terms.

## Can all three types really matter?

Yes. Take the [two-root plane assignment](Review.md#a-better-assignment-on-the-actual-complex) and set $h_0$ to its active-link error bit $R=H+f+g$, with $B=0$. This moves the errors to the inactive half, retaining the improvement $1/q^2$. No type can be removed by adding a vertex coboundary.

* For type 3, restricting the two vertex terms to $S=T=0$ would make $R$ an endpoint sum, impossible by the link estimate for $H$.
* For type 1 fix $y,S,s$, and vary $t$ and $(u,v)$ independently. One incident vertex depends only on $t$, the other only on $(u,v)$. The switch is the product of two nonconstant bits, the marked-half test and the plane test. A two-by-two rectangle has odd sum, impossible for a sum of vertex terms.
* For type 2 fix $x\in I,r,T$ and vary $t$ and $(u+xy,v+x^2y)$. The same rectangle works since the unique plane intersection ranges through both halves and $P(x)\ne0$.

Run `python3 -I -B lamps.py` to reproduce the [checks](lamps.py). They verify the counting constants, field identities and sample pair ranks at full size. See [output](lamps.log). The argument is handwritten. It covers assignments on $X$ and their pullbacks. Arbitrary dependence of the interaction on the other coordinates, higher mixed degrees and switches varying by sheet remain outside this argument. In particular the construction does not improve the earlier numerical upper bound or contradict the paper.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/intro.tex#L23-L29
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L4-L19
[edges]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L42-L44
[links]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L75-L81
[lamp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L2-L9
