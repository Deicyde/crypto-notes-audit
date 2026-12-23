# Note 218 · At most two planes can use every coordinate in an optimal even-dimensional cover

**Verdict.** The [main theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L7-L12) survives the audit. The permanent and freezing arguments imply further restrictions on equality. For the real cube in dimension $n=2r\ge2$, an optimal essential cover has $r+1$ hyperplanes. **At most two of them can involve every variable.** The number two is attainable for every $r$.

Consequently, the [separate condition of Sauermann and Xu](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/grow.tex#L49) needs **at least $r+2$ hyperplanes when $r\ge2$**. The note proves $r+1$ as a lower bound under that condition, so the sharper result is compatible with its theorem. In dimension four the minimum under the separate condition is exactly four.

These are additional mathematical deductions. The independent finite checks below supplement the proof. They do not constitute a Lean formalization or a claim of priority.

## 1. What survives freezing

Write $C$ for an essential cover, $m=|C|$, and $N(D)$ for the variables in a subfamily $D$. A vertex private to a row satisfies that equation alone. Every row has a private vertex by irredundancy.

Start [the freezing argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L19-L28) at **any** proper $D\subsetneq C$. Freeze $N(D)$ at a vertex that $D$ misses. The outside equations cover that face. [Freezing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Freezing.lean#L17-L31) leaves exactly the old support minus the frozen variables. The [crowded-set lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/CrowdedSet.lean#L31-L39) and [lifting step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Freezing.lean#L53-L60) give a nonempty block of $k$ outside equations adding at most $2k-2$ variables. Constants are permitted. A duplicate after freezing can only decrease the image cardinality. If every variable was frozen, the covered face is a point.

Repeat with a fresh missed vertex after each enlargement. The starting family need not itself be crowded. Since at least one block is added, summing the increments gives

$$
n-|N(D)|\le 2(m-|D|)-2. \tag{1}
$$

The same conclusion holds under the separate condition that for every vertex and every coordinate some equation through the vertex uses that coordinate. In that case, whenever $D$ misses a variable, the outside equations using that variable cover the cube. Freeze at any vertex. If $D$ already involves everything, add a singleton. These are [exactly the two cases in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L37-L58).

For $m=\lceil n/2\rceil+1$, (1) gives $|N(D)|\ge2|D|$ in even dimension, or $|N(D)|\ge2|D|-1$ in odd dimension. Every proper nonempty subfamily is therefore uncrowded. No such subfamily can cover the cube. Under the separate condition this proves irredundancy, and at a private vertex the unique covering row must involve every variable.

## 2. What one full row forces

Use sign coordinates $x_i\in\{-1,1\}$ instead of bits, by the affine change $x_i=2y_i-1$. Call a row *full* if its equation $\sum_i a_i x_i=b$ has all $a_i\ne0$. Suppose $n=2r$ and $p$ is a nonzero function on this cube of multilinear degree at most $r$, vanishing outside that row. We claim that $b=0$ and that every point with $p(x)\ne0$ satisfies

$$
\sum_{i:\,|a_i|=t} a_i x_i=0
\quad\text{for every coefficient magnitude }t. \tag{2}
$$

In particular $\sum_i\operatorname{sgn}(a_i)x_i=0$ at each such point.

**Proof.** Put $z_i=a_i x_i$ and $c_i=a_i^2$. The squarefree monomials $z_S$ are a basis of functions on the cube, and $z_i^2=c_i$. Equip this coefficient space with the inner product making that basis orthonormal. Let $U_i$ adjoin $i$ to a basis index not already containing it, and be zero otherwise. Let $D_i=U_i^*$ delete $i$ when present and be zero otherwise. For a weight vector $w$ write $U_w=\sum w_iU_i$ and similarly $D_w$. Write $U,D$ for unit weights.

Multiplication by $\sum z_i$ is $U+D_c$. On level $k$, consisting of monomials of degree $k$, direct application to a basis vector gives

$$
[D,U]=(2r-2k)I,\qquad
\|Uq\|^2=\|Dq\|^2+(2r-2k)\|q\|^2.
$$

Thus $U$ is injective below level $r$. Since $(U+D_c)p=bp$, the highest component of $p$ is killed by $U$. It must be at level $r$. Denote it by $q$. The norm identity gives $Dq=0$. At level $r$ the equation is $Up_{r-1}=bq$. Its two sides are orthogonal, so $b=0$. At level $r-1$ we have $Up_{r-2}=-D_cq$, taking negative levels to be zero. Again the two sides are orthogonal since $D$ commutes with $D_c$ and $Dq=0$. Hence $D_cq=0$. Now $p-q$ is annihilated by $U+D_c$ and has degree below $r$. Injectivity at its highest level forces $p=q$.

To separate equal magnitudes, set $H=[D_c,U]$. This operator kills $q$. It is diagonal with eigenvalue $\sum_{i\notin S}c_i-\sum_{i\in S}c_i$ on $z_S$. Hence

$$
[H,U_w]=-2U_{cw},\qquad [H,D_w]=2D_{cw}
$$

with coordinatewise multiplication of weights. Starting with $Uq=Dq=0$ and iterating, both operators with weights $w_i=f(c_i)$ kill $q$ for every polynomial $f$. Interpolate on the finitely many distinct $c_i$ to take $w$ equal to the indicator of one magnitude class. Then $U_w+D_{cw}$ kills $q=p$. This is multiplication by $\sum_{i:\,|a_i|=t}a_ix_i$, proving (2).

## 3. Replacing rows and separating parity

In an optimal even-dimensional essential cover, omit a full row and multiply the other $r$ affine factors. The resulting function $p$ has degree at most $r$. Its nonzero set consists precisely of the omitted row's private vertices, so it meets the hypotheses of section 2.

Replace that row by its sign equation $\sum_i\operatorname{sgn}(a_i)x_i=0$. Equation (2) preserves all of its private vertices. All other vertices were already covered by unchanged rows. Any subcover must still contain the new full row. An irredundant subcover therefore uses every variable, and [the minimum-size theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Main.lean#L21-L32) prevents it from having fewer than $r+1$ rows. Thus the replacement preserves essentiality and size, even ruling out a coincident new row. Repeat until all full rows are sign equations.

Each sign equation $\sum s_ix_i=0$ covers vertices of only one parity $\prod x_i=(-1)^r\prod s_i$. If two full rows have the same parity, the other $r-1$ rows cover the opposite parity class. Their product $P$ has degree at most $r-1$ and is supported on a single parity class, say $\sigma$. Thus $P=\sigma(\prod x_i)P$ as functions on the sign cube. The right side has only degrees at least $r+1$, since multiplying by $\prod x_i$ complements each squarefree index. Uniqueness of the multilinear expansion gives $P=0$, contradicting irredundancy. There is at most one full row of each parity.

**Sharpness.** Take coordinates $u,v$ and $r-1$ pairs $z_j,w_j$. Use the $r-1$ equations $z_j=w_j$ and the two full equations

$$
u+v+\sum_j(z_j+w_j)=0,\qquad
u-v+\sum_j(z_j+w_j)=0.
$$

If every pair is opposite, exactly one full equation holds. Each pair equation has a private vertex with that pair and $u,v$ all $+1$, and all other pairs opposite. This proves attainability, including $r=1$.

**The separate condition.** Section 1 shows that equality $m=r+1$ would require every row to be full. This is impossible for $r\ge2$, giving $m\ge r+2$. For $n=4$, take the zero-right-hand-side normals $(++++),(--++),(-+++),(+-++)$ in sign coordinates. Each covers the six vectors at Hamming distance two from it. The first two cover the even parity class and the last two cover the odd class. Indeed each normal misses only itself and its negative within its own class, and those missed pairs are disjoint within each class.

## 4. An independent consequence for permanents, in either parity

Every proper subfamily $D$ of an optimum satisfies the $2k-1$ support condition for **each** nonempty $k$-row subset by (1). Thus [Note 214's permanent theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Applications/Permanents.lean#L13-L22) gives a nonzero $|D|\times|D|$ permanent on those rows. It is [a squarefree top-degree coefficient](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/WhyTwo/Terms.lean#L44-L54) of their product. Reducing repeated variables via $y_i^2=y_i$ only lowers degree. Every proper subproduct has exact Boolean degree $|D|$, even though the full product vanishes everywhere. In even dimension we may even delete any one column first since $2k$ columns were available. The [common-row step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/two.tex#L23-L25) used in the odd case is justified by [submodularity, with the empty system handled separately](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L31-L50).

**One extra row suffices to break this property for every $n\ge2$.** In bit coordinates take $x,y$ and $n-2$ remaining bits in $s=\lceil(n-2)/2\rceil$ pairs $z_j,w_j$, using zero for a missing last partner. Use

$$
x+2y=0,\quad x-2y=-2,\quad
x+z_j-w_j=1\ (1\le j\le s),\quad
x+\sum_j(z_j+w_j)=s+1.
$$

At $x=0$ the first two rows split the vertices by $y$ and each is private when the remaining bits are zero. At $x=1$ neither holds, and the remaining rows give [the pairing construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L16-L20). Taking every pair $(1,0)$ witnesses the sum row, and switching one pair to $(0,0)$ witnesses that pair row. For $s=0$ the sum equation is simply $x=1$. All variables appear. The first two factors satisfy $(x+2y)(x-2y+2)=3x$ on the cube, of degree one instead of two.

## 5. Checks and the one small wording discrepancy

[Examples.lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Examples.lean#L18-L43) describes inserting the sum-zero equation into the first-bit cover as adding a third, redundant plane. At parameter zero the ambient dimension is one. The sum-zero equation already is the first-bit-zero equation, so the finite set has size two and is essential. The displayed lemma claims only coverage and use of all variables, both true. The following nonessentiality lemma correctly starts in dimension two. I found no corresponding mistake in the paper's main theorem.

Run `python3 profiles.py` with Python 3.10 or newer. [The script](profiles.py) and [output](profiles.log) provide three independent checks.

* For $1\le n\le4$ the script enumerates all achievable pairs of covered vertices and variable supports for real hyperplanes meeting the cube. The tests are dot products of $(a,-b)$ with $(y,1)$ and with coordinate axes $(e_i,0)$. The zero tests have a basis of size at most $n$. Conversely every proper span of tests can be realized as precisely its closure among the tests by choosing a vector in its orthogonal complement outside finitely many proper subspaces. The script enumerates these spans by integer elimination, discards empty traces and zero normals, and builds irredundant profile sets by branching on an uncovered vertex. A full row cannot hit more than half the cube, and the same bound holds for any nonconstant equation by fixing all but one involved coordinate. At dimensions one through four the counts of optimal profile sets are $1,1,182,160$. These are sets of incidence and support data, with coordinate labels retained.
* For $n=2,4,6$ the script tests (2) by a different method. For each sorted normal with entries from $1$ through $4$ and each nonempty level set, it restricts every sign character of degree above $n/2$ to the level set. A function of degree at most $n/2$ supported there must be orthogonal to all those rows. Integer elimination checks that the unit vector at each point forbidden by (2) or by $b\ne0$ belongs to their span. Permuting and flipping coordinates handles all signs and orders of the sampled magnitudes.
* The script exhausts vertices of the two-full-row construction through dimension twelve, the four-plane example, and the one-extra-row family through dimension fourteen.
