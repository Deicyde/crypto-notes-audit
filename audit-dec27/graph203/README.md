# Note 203 · At degree nine the graph expands while relative distance can vanish

**The statement survives the check.** For each allowed local dimension at degree nine, there are arbitrarily long codes in [Theorem 1.1][paper] and its regular companion with relative distance tending to zero. This holds even at the smallest permitted dimension, where the regular code's minimum **number** of nonzero positions grows exponentially in the extension degree. The [uniform conductance result](../../v1-audit/203/Tanner.md) is compatible with both facts. In particular, the [introductory wording][overview] about large distance on constant-degree expanders needs a relationship between the local distance and the expansion if read as promising a positive relative distance. The numbered theorem retains that dependence.

## Which conclusions apply?

Put $q=h^2$, $m=[K:F]$, $k=\rho q$. In the [formal statements][statement] the projective line uses $k$ and the regular graph uses $d=k-1$. The [local space][code] has dimension $d+1$ in this range. The [construction][lines] uses exactly the two restrictions in the paper, with $z/0=\infty$. The regular graph instead has edges $g\in\mathrm{SL}_2(K)$ and [tagged endpoints][vertices] $gU_0,gU_1$. Its [steps][steps] are upper and lower unitriangular matrices with parameters $t^h/z$ and $t$. The twist permutes $F$, so each subgroup has order $q$ and the two intersect only at the identity. Two edges sharing both endpoints must coincide. The tags exclude loops. The [additive action][additive] ensures that the set of incident edges is independent of the edge used to name a vertex. None of this asserts simplicity for the [projective-line graph](../regular203/README.md).

The [proof][main] supplies regularity, endpoint injectivity, connectedness and the induced-density bound **before** taking a rate. In particular [connectedness][connect] uses $q>3$, including $q=4$. The separate unbounded-size statement quantifies over every finite base field. The two code statements require square order, and only the code bounds require $2h<k\le q$. [Theorem 4.1][expand] concerns the cover and gives the stated density test on the connected regular graph. The [proof by volume][descent] gives Corollary 4.2 on the connected action without the regularity hypothesis.

| Degree $q$ | Allowed $k$ | Strictly positive distance bound in Theorem 1.1 | In Corollary 4.2 with $d=k-1$ |
|---|---|---|---|
| 4 | none | none | none among allowed $k$ |
| 9 | 7–9 | none | none |
| 16 | 9–16 | none | none |
| 25 | 11–25 | 11–14 | 11–15 |

The theorem's lower rate is positive at every allowed $k$. Its distance bound is positive exactly for $k<q-2h$ among them, while the corollary permits $k=q-2h$ too. The [paper][distance] flags this small-degree limitation and the [formal proof][main] uses nonnegativity when the bound is nonpositive. At $(q,k)=(9,7)$ the actual lower bounds in Theorem 1.1 are $1/81$ for rate and $-8/81$ for distance.

We rechecked the [conductance proof](../../v1-audit/203/Tanner.md) at the two delicate degrees. The action is transitive on each part separately. The mean density of an intersection with a random translate is therefore the **mean of the squared part densities**, as used there. For a proper extension $|K|\ge81$, the distinct square multipliers of any nontrivial additive character give at least 40 independent eigenvectors. The exact numerical contradiction has margin $13709/3240000$. For $K=F$ the four alternating factors suffice, since only two can change a given endpoint indicator. There is no inference of positive conductance at degree four from the numerical test.

## A sparse word on both interfaces

For each odd $m\ge1$ take

$$
D=\mathbb F_h,\quad F=\mathbb F_{h^2},\quad
E=\mathbb F_{h^m},\quad K=\mathbb F_{h^{2m}}.
$$

Inside $K$, the intersection of $E$ and $F$ is $D$ and they generate $K$, by the gcd and lcm of their degrees over $D$. Take $z$ generating $E^\times$. Thus $F(z)=K$ as required. Generating $K^\times$ is unnecessary.

On the regular graph take the indicator of $J=\mathrm{SL}_2(E)$. If $g u_i(s)\in J$, then $g u_i(t)\in J$ exactly when $u_i(t-s)\in J$, equivalently $t-s\in D$. This uses $z\in E^\times$ and Frobenius preserving $D$. On the projective line take the indicator of $E\cup\{\infty\}$. In the second restriction $z/(y+t^h)$ belongs to this set exactly when $y+t^h\in E$, including a zero denominator. So here too each nonempty line support is a coset $s+D$.

In both cases the zero word handles empty intersections. For a nonempty one use the polynomial

$$
1+\left((T-s)^h-(T-s)\right)^{h-1}.
$$

For $x\in F$, $b=x^h-x$ satisfies $b^h=-b$. Hence $b^{h-1}=-1$ when $b\ne0$. The polynomial has degree $q-h$. These words are valid for $k\ge q-h+1$. At any smaller $k$, even an arbitrary nonzero word supported inside the indicated set is impossible. Each touched ordinary line would need at least $q-k+1>h$ nonzero entries by the polynomial root bound, and every position lies on such a line of one type or the other.

Writing $M=h^m$, the relative weights are

$$
\frac{|J|}{|\mathrm{SL}_2(K)|}=\frac1{M(M^2+1)},\qquad
\frac{M+1}{M^2+1}.
$$

Both tend to zero. This covers **all** allowed $k$ at degree nine and $13\le k\le16$ at degree sixteen. It leaves $9\le k\le12$ at degree sixteen open and does not touch the large-field positive-distance application.

## A direct test of the expansion constant

The vertices touched by $J$ induce **exactly** the edges of $J$. In fact, if $g=j_0 U(a)=j_1 L(b)$ with $j_0,j_1\in J$ and upper and lower unitriangular steps $U,L$, then $U(a)L(-b)=j_0^{-1}j_1\in J$. Its off-diagonal entries $a,-b$ lie in $E$, so $g\in J$. The induced graph is therefore $h$-regular. Its fraction of all vertices is

$$
\gamma=\frac{2|J|/h}{2|\mathrm{SL}_2(K)|/q}=\frac{h}{M(M^2+1)}.
$$

This also tests the [paper's cover statement][cover]. In each connected component of the cover, projection onto the connected base has equally many lifts of each edge, since a step and its inverse biject adjacent fibers. Each lifted vertex projects bijectively on its incident edges to the corresponding base star by the injective step parameters. Counting the lifts of one incident edge gives the same multiplicity for every vertex. Thus the inverse image of the touched vertices has the same fraction and induced average degree.

Consequently a uniform upper bound $\gamma q+\mu$ for induced average degree on these graphs requires $\mu\ge h$ by letting odd $m$ grow. Theorem 4.1 gives $2h$. This factor-two comparison applies even at degree four, independently of the missing rates there.

## Why the absolute weight still grows

For **every** allowed generator, the regular graph has girth at least $4m+2$, counting graph edges, before any incidence subdivision. A simple cycle of length $2r$ changes edges at alternating endpoints by nonzero steps. Starting at an upper turn, write the product as $B(T)=\prod_{i=1}^r U(a_iT)L(b_i)$ with $a_i,b_i\in F^\times$, using upper and lower unitriangular matrices. It satisfies $B(1/z)=I$. The trace minus two has degree exactly $r$ since its leading coefficient is $\prod_i a_i b_i$. At $T=0$ the product is lower unitriangular. The minimal polynomial $P$ of $1/z$ has degree $m$ and $P(0)\ne0$. It divides every entry of $B-I$. Thus $P^2$ divides $\det(B-I)=2-\operatorname{tr} B$, which also vanishes at zero. This gives $r\ge2m+1$.

Each nonzero support has minimum degree at least $\ell=q-k+1$ on its touched vertices. For $\ell\ge2$, grow trees to depth $2m$ from the ends of one supported edge, excluding that edge. A collision would give a cycle of length at most $4m+1$. Counting vertices and then incidences gives at least $\ell\sum_{j=0}^{2m}(\ell-1)^j$ edges.

At degree nine, $k=7$ therefore requires at least $3(2^{2m+1}-1)$ positions. At $k=8$ the minimum equals the girth. Local degree at most seven is exactly a zero sum on nine points, since all monomials of degrees zero through seven sum to zero and the two spaces have dimension eight. Alternating $1,-1$ on an even cycle attains its length. Conversely every nonempty support contains a cycle. The girth is $O(m)$ by growing a tree up to just below half the girth in the full degree-nine graph with fewer than $9^{3m}$ vertices. At $k=9$ the minimum is one.

## The first exact comparison

At $q=9,k=7,K=F,z\in\mathbb F_3^\times$ the regular minimum is **24** and the projective minimum is **3**. The subgroup above gives 24. With fewer than 24 supported edges and minimum degree three, each part has at most seven touched vertices. Each vertex sees at least six others in its part at distance two, since there is no four-cycle. Thus each part has seven, every degree is three, and every pair on one side has exactly one common neighbor. This is the seven-point plane.

In the base graph the two endpoints are the columns $x,y$ of a determinant-one matrix. All choices with $\det(x,y)=1$ occur, so these incidences embed as affine points and lines. In the seven-point plane take the four points off any one line. No extra incidence between the chosen points and lines is possible, since a pair of points would then share two lines. The four points off the line have no collinear triple, since every other selected line meets the omitted line and contains only two off it. The intersections of opposite sides are the three points of that line. In projective coordinates one can send the four points to the coordinate points and $(1,1,1)$ by a change of basis and diagonal rescaling. The three intersections then have coordinates $(1,1,0),(1,0,1),(0,1,1)$, which are not collinear in characteristic three. This rules out the smaller support.

For the projective code choose three elements $S$ of the four-element norm-one subgroup of $F^\times$. Put $f(T)=\prod_{a\in F\setminus S}(T-a)$ on $F$ and $f(\infty)=0$. Its first restrictions have degree at most six. On the second lines the value is $f((y^h+t)/z^h)$, since for $x=z/(y+t^h)$ the change $x\mapsto x^{-h}$ fixes $S$ pointwise and permutes its complement, interchanging zero and infinity. The ordinary local minimum of three gives the matching lower bound.

## Verification boundary

[Graph.lean](Graph.lean) independently checks the coset reduction, induced-edge criterion given the factor test, indicator and degree bound from the displayed field hypotheses, the alternating matrix recurrence, determinant and cycle inequality from the four divisibilities, and the diagonal-point obstruction. The field tower, graph identifications, minimal-polynomial application, counting and code arguments above are written proofs. This does not rebuild the source or import the previous audit proof.

[check.py](check.py) independently builds finite fields from cyclic powers of a polynomial root. It checks both projective restrictions for every translate, all lines based at subgroup elements and all upper-lower parameter pairs in the smaller regular examples, and short alternating products by matching two halves. At $|K|=729$ it checks all 39,312 subgroup-based rows and excludes regular cycles through length 12. Two explicit seven-step products witness girth exactly 14, hence minimum weight 14 at $k=8$ for this generator. At $|K|=4096$ only the projective test runs. The degree-four data test the construction outside the allowed rate range. See [finite results](check.log) and [Lean reports](expected.log).

Run with Python 3.10+, Lean 4.34.1 and the pinned project's Mathlib dependencies already built. From this folder, with those dependencies on `LEAN_PATH`, run `sh replay.sh`. The script rejects warnings and proof placeholders and compares both logs.

[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/README.md#L5-L11
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/intro.tex#L13-L21
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L17-L40
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L55-L66
[lines]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L135-L157
[vertices]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L81-L104
[steps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line/Graphs.lean#L22-L54
[connect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line/Graphs.lean#L56-L78
[expand]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L110-L125
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line.lean#L23-L57
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/distance.tex#L3-L7
[additive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Hypergraph.lean#L40-L82
[descent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Distance.lean#L75-L107
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/distance.tex#L36-L53
