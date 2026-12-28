# Note 193 · How close are the vertex dimensions to one quarter?

**Both main conclusions survive.** Write $r_{ik}=\dim_K L_v/|v|$ for an actual vertex of type $ik$. The paper uses [lower bounds][vertex] for these numbers. At $Q=256$, $q=65536$, the table gives a first lower bound and an upper bound strictly below one quarter. Neither depends on the half-sets, cover, permutations or toggles. The [final section](#further-gain-from-sums-of-monomials) improves the lower bound on the resulting disagreement coefficient to $0.12011723$ (rounded down).

| Type | Lower bound on $r_{ik}$ | Upper bound on $r_{ik}$ |
| --- | ---: | ---: |
| 23, 31 | $4261608961/17179869184$ | $65281/262144$ |
| 12 | $1057095169/4294967296$ | $32577/131072$ |

The [pair estimate][pairs] and [final inequality][count] give $M+D\ge cN$ with $c=r_{12}+r_{23}+r_{31}-5/8$. Thus

$$
119/1024 < 1007090179/8589934592 \le c \le 7969/65536 < 1/8.
$$

The lower endpoint alone exceeds the [finite-cover threshold][intro] $1/9$ at $M=0$ and contradicts the [approximate-action upper bound][sofic] $10/99$. The upper endpoint limits what substituting exact vertex dimensions into this particular inequality can achieve. It puts no upper bound on the actual disagreement of an assignment. The paper never needs equality at one quarter.

## A lower bound using cancellation

Set $m=q/2$, $x=x_i$, $y=x_k$, $z=z_i$, $w=z+x\bar y$. Use the [vertex coordinates and degree test][basis]. For types 23 and 31 the paper's basis already counts $[Q(m-(Q-1)/2)]^2$ admissible monomials before rounding.

For type 12 replace $w_4$ by $s=w_4+xw=z_4+xz$. On the first family of edges $s$ has degree at most one in $x$. On the other it is constant. Use

$$
x^a y^b w^c \bar z^d s^e \bar z_4^f,\qquad
0\le c,d,e,f<Q,\quad 0\le a<m-c-e,\quad 0\le b<m-d-f .
$$

These satisfy both degree tests. At fixed $x,y$, the highest power of $z_4$ in $s^e\bar z_4^f$ is $e+Qf$, with coefficient one. For the largest such degree in a relation the remaining factors $w^c\bar z^d$ have distinct leading degrees $c+Qd$ in $z$. Both univariate degree ranges are below $q$. Descend in $z_4$ degree, then use uniqueness of polynomial coefficients in $x,y$. This proves independence even though $s$ contains $z$. Counting gives $[q(m-Q+1)]^2$ monomials. Divide by $q^4$ for type 12 and by $q^3$ otherwise.

## Why the whole space falls short of one quarter

The [group coordinates][group] identify the central translations with $Z=K$ or $K^2$. They permute edges and preserve degrees. Retain one bit $t=\operatorname{Tr}(z)$ or, for type 12, $t=\operatorname{Tr}(z+z_4)$, using absolute trace to $\mathbb F_2$. This is onto because the trace polynomial is nonzero of degree $m<q$. Let $H$ be its kernel in $Z$.

On any $H$-stable space each generator $g$ satisfies $(g-1)^2=0$, so its fixed space has at least half the dimension. The generators commute. Imposing a binary basis of $H$ in succession gives $\dim L_v\le |H|\dim L_v^H$. Since $|v|=2|H|q^2$, it suffices to bound $\dim L_v^H/(2q^2)$.

An invariant function has the unique form $A(x,y)+tB(x,y)$. Along $x$ both coefficients must have degree below $m$ in $x$. Along $y$ the constant bit is $t+T$, where $T=\operatorname{Tr}((x+\epsilon x^2)y^Q)$ with $\epsilon=1$ for type 12 and zero otherwise. Thus $B$ and $A+TB$ must have degree below $m$ in $y$. Use the unique polynomial of degree below $q$ in each variable. Then $B$ lies in the $m\times m$ low-degree square. In $A$ the low-low coefficients are free, the low-high coefficients are prescribed by $TB$, and existence is equivalent to

$$
P_{\ge m,\ge m}(TB)=0 .
$$

Here $P$ keeps only monomials with both exponents at least $m$. If this map on $B$ has rank $R$, the invariant dimension is exactly $2m^2-R$, so $r_{ik}\le 1/4-R/(2q^2)$.

### Counting the obstruction rank

The monomials of $T$ shift the exponent pair by $(2^j,2^{(j+8)\bmod16})$, $0\le j<16$. Type 12 adds $(2^{(j+1)\bmod16},2^{(j+8)\bmod16})$. These are distinct and all shifts are at most $m$ per axis, so $TB$ never needs further exponent reduction. Write $h$ for the largest first shift paired with second shift $m$, and $k$ for the largest second shift paired with first shift $m$. Then $(h,k)=(128,128)$ or $(256,128)$ for type 12. Every shift $(u,v)$ has $u\le h$ or $v\le k$.

Translate output indices by $(-m,-m)$. The only contributing input regions are two strips and their corner, with integer intervals half open.

* $[m-h,m)\times[0,m-k)$ maps onto $[0,h)\times[0,m-k)$. A surviving shift must have $v>k$, so $u\le h$. The shift $(h,m)$ identifies the rectangles bijectively. All other surviving terms have smaller second index or the same second index and smaller first index, giving a triangular matrix with diagonal one.
* $[0,m-h)\times[m-k,m)$ maps onto $[0,m-h)\times[0,k)$ by the same argument using $(m,k)$ and ordering first by the first index. The two image rectangles overlap in $hk$ entries.
* $[m-h,m)\times[m-k,m)$ contributes $hk$ more independent columns. Project onto $[0,h)\times[m-k,m)$, disjoint from both previous images. The shift $(h,m)$ again gives a triangular matrix with diagonal one. Terms with $v<m$ have $v\le m/2$ and cannot reach the projection.

Therefore $R=h(m-k)+k(m-h)$, giving $8{,}355{,}840$ or $12{,}517{,}376$ for type 12. This is an exact rank for the one-bit quotient. The invariant-space inequality can lose information, so the full dimensions remain bounded on both sides.

[Reproduce the calculation](dimensions.py) with Python 3. The [output](dimensions.log) includes direct binary elimination for $q=16,64,256$ and integer arithmetic on the proved formulas at $q=65536$. This is a mathematical check independent of the Lean development. The binary matrices have the same rank over $K$ by extension of scalars. No full-size matrix was materialized.

## Further gain from sums of monomials

The lower bounds above count individual basis elements. Some combinations pass both degree tests even though their individual terms exceed one degree limit. Including them gives

$$
r_{23},r_{31}\ge \frac{4278124803}{17179869184},\qquad
r_{12}\ge \frac{2122383489}{8589934592},\qquad
c\ge \frac{257949793}{2147483648}\approx 0.12011723.
$$

For types 23 and 31 this puts the dimension fraction within $0.00000762$ of the upper bound. The exact fraction is still open in this check.

Use the same monomial basis, now allowing $0\le a,b<q$ and omitting the extra factors by setting $e=f=0$ outside type 12. The earlier independence proof applies to this whole basis. Fix $d,e,f$ and $0\le u\le Q-2$. Take

$$
a+c+e=m+u,\qquad 1\le b<m-d-f,\qquad 0\le c<Q .
$$

The resulting $a$ lies in $[0,q)$. Group terms by $B=b+Qc\bmod(q-1)$. In one group of size $n$, impose on the coefficients $\lambda_{c,b}$ the $u+1$ homogeneous conditions

$$
\sum_{(c,b)} \lambda_{c,b}\binom{c}{j}=0,\qquad 0\le j\le u.
$$

Indeed, in $x^a y^b w^c$ the term of $z$-degree $j\le c$ is

$$
\binom{c}{j}z^j x^{m+u-e-j} y^{b+Q(c-j)}.
$$

For each $j$ the displayed powers of $y$ agree as functions across all contributing terms, since the exponents are congruent modulo $q-1$ **and positive**, including agreement at zero. The conditions cancel every term with $j\le u$. Multiplying by the common $\bar z^d s^e\bar z_4^f$ adds at most $e$ to the $x$-degree, leaving it below $m$. The other degree test holds term by term.

The same construction works with $b+d+f=m+u$, $1\le a<m-c-e$. Fix $c,e,f$, vary $d$, and group by $a+Qd\bmod(q-1)$. Expand $\bar z^d=(\bar w+x^Qy)^d$ on the second family of edges. The common $\bar z_4^f$ adds at most $f$ to the $y$-degree. The two constructions and the original family have disjoint basis supports, since the first exceeds only the first degree budget, the second only the second, and the original exceeds neither.

For fixed $d,e,f$ in the first construction the group sizes are independent of $u$, and $n\le Q$ since $B,c$ determine at most one eligible $b$. Each group gives at least $\max(n-u-1,0)$ dimensions. With $p=Q/2$, summing over $u$ gives $\binom n2\ge(p-1)(n-p/2)$ because $(n-p)(n-p+1)\ge0$ for integer $n$. Summing over all $q-1$ residues, including empty groups, uses $\sum n=Q(m-d-f-1)$. The second construction contributes the same total. Hence the dimension gain is at least

$$
2\sum_{d,e,f}(p-1)\left[Q(m-d-f-1)-(q-1)p/2\right].
$$

The [supplementary check](cancellations.py) expands kernel vectors at $q=16,64$ and evaluates this lower bound at the actual $q$. See the [calculation log](cancellations.log).

[vertex]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/vertex.tex#L14-L25
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/vertex.tex#L27-L71
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L4-L33
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L33-L51
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L95-L100
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/intro.tex#L13-L27
[sofic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/sofic.tex#L30-L34
