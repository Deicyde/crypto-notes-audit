# Note 195 · A smaller upper bound for the original binary limit

At $q=64$, degree 16, let $L$ be the limit of the normalized dimensions along the [original congruence chain](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L35). We obtain
$$
\boxed{4\le L\le 25575421/131072=195.12497711181640625.}
$$
The [previous upper bound](https://github.com/Deicyde/crypto-notes-audit/blob/9b374c012c8fa8f1f822c4aa6ea6e5bdc46f45d1/findings-62-65/Shift.md) was $12489/64=195.140625$. This small improvement comes from a strict dimension drop on the **next** cover. The lower bound is from [the four-fiber construction](Sum.md).

## The two intermediate maps

At level four use $x,y,t,u,v$ as in [Fiber](Fiber.md). The last three entries are $[z^2]g_{11},[z^3]g_{12},[z^3]g_{21}$. Above the origin, multiplication adds the three coordinates independently. Indeed all first-order entries vanish, and the determinant fixes the other diagonal coefficient. The rectangle commutators have these triples
$$
(ab,a^2 b,ab^2),\qquad a,b\in\mathbb F_{64},
$$
where $a$ is the eighth power of the first step label. They span the entire triple space over $\mathbb F_2$. Any linear functional vanishing on them is $\operatorname{Tr}(Aab+Ba^2 b+Cab^2)=0$ for all $a,b$ by the nondegenerate trace pairing. Varying $b$ gives $Aa+Ba^2+(Ca)^{32}=0$ for all $a$. Degree below 64 forces every coefficient to vanish. Thus forgetting $u$ gives a 64-fold map from level four to an intermediate cover $X$, and forgetting $v$ gives another 64-fold map from $X$ to level three. The kernel above level three is central, since multiplying an order-three term by a positive-order term gives zero modulo $z^4$. Hence the intermediate quotient and its lines are well defined.

Write $M_4,M_X,M_3$ for the solution spaces at degree 16. Summing on the fibers of a quotient gives a linear map on solutions, called transfer here. Each line downstairs lifts to disjoint lines with the same parameter. We will verify
$$
\dim M_3=12489,\qquad
\operatorname{rank}(M_X\to M_3)\le12431,\qquad
\operatorname{rank}(M_4\to M_3)\le12041.
$$

## Restrictions on transfers

Write $g$ for a transferred function in $M_3$. On the surface use $c=t-x^8y$. For $0\le i,j\le3$ let
$$
A_{ij}(x,y)=\sum_t t^i(c^8)^j g(x,y,t).
$$
The multiplier has line degree at most $r=\max(i,j)$ by [the level-three coordinates](Fiber.md). Thus $A_{ij}$ is a fiber sum at cap $16+r$ on the cover from which $g$ came. In particular for transfer from level four and $i,j\le1$, [Binary](Binary.md) bounds the individual degrees by $1+r$.

For transfer from $X$ we claim the $x$-degree is at most $9+r$ for all sixteen moments. The [checker](limit.py) includes explicit polynomials in $C=T-1,W=Z-1$ from [Fiber](Fiber.md). Both coordinates remain defined on $X$ because they use only $x,y,t,v$. For each $10\le e\le19$, the listed polynomial expands in $T,Z$ to one plus terms of row weight $8(a+k)$ for $T^a Z^k$. Every such weight plus $e$ reduces modulo 63 to a number greater than $\min(e+6,19)$. All column weights exceed 19 modulo 63. The [punctured-line argument](Sum.md) kills the coefficient of $x^ey^0$ whenever $10+r\le e\le16+r$. Translating in $y$ kills the entire coefficient of $x^e$, proving the claim.

## Finite ranks

Impose the row condition directly by writing $g$ as a sum of $x^a y^b t^k$ with $a\le16$ and $b,k<64$. Substitute $t=c+x^8y$ and kill every term of $y$-degree above 16 after reduction by $X^{64}=X$. Then add the moment restrictions above. In the moment with indices $i,j$, select $e$ factors of $xy^8$ from $(t^8+xy^8)^j$. A term contributes exactly when $k+i+8(j-e)=63$, by field power sums and the bound $k+i+8j<126$. The coefficient is $\binom je$ modulo two, at the reduced exponents $(a+e,b+8e)$.

All these linear equations separate by $(a+8k,b+k)$ modulo 63. For a fixed moment and output exponent pair this follows by substituting $k=63-i-8(j-e)$ and $64\equiv1$ modulo 63. The binary elimination in [limit.py](limit.py) gives the three dimensions stated above. Only necessity of the moment restrictions is used.

## From ranks to a normalized deficit

Let a finite 2-group of order $n$ act on a space $M$ over the construction field. Write $r$ for the dimension of its invariants and $s$ for the rank of its group sum. Then
$$
nr-\dim M\ge r-s.
$$
Indeed $M$ embeds equivariantly in $r$ regular copies. Choose $r$ functionals restricting to a basis on the invariants and record all their translates. Any nonzero kernel would have a nonzero fixed vector by orbit counting. The group sum on the ambient space has rank $r$, and restriction to a subspace loses at most its codimension. For our quotient maps invariants identify with downstairs solutions, and the group sum repeats the transfer on each fiber.

Set $\delta=64\dim M_3-\dim M_X$ and $\epsilon=64\dim M_X-\dim M_4$. Thus $\delta\ge58$, and the first transfer $M_X\to M_3$ has rank at least $\dim M_3-\delta$. The image of $M_4\to M_X$ has codimension at most $\epsilon$ in $M_X$, so the composite has rank at least $\dim M_3-\delta-\epsilon$. Hence $\delta+\epsilon\ge448$ and $64\delta+\epsilon\ge63\cdot58+448=4102$. Dividing the bound on $\dim M_4$ by $64^3$ and applying [monotonicity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L37-L45) proves the result.

Run **python3 -B limit.py** and compare [the log](limit.log). The group, representation and transfer arguments are written proofs. The finite elimination does not compute the entire dimension at level four.
