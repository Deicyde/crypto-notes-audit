# Note 218 · How many witnesses survive the odd-dimensional restriction?

**Every equation in the [paper's construction][paper] has exactly $2^{\lfloor n/2\rfloor}$ private vertices in dimension $n$, the fewest possible for any essential cover of that size.** In particular setting the last bit to zero preserves half the witnesses of every equation. The [Lean argument][lean] needs just one for each. No loss of a row or failure of the upper bound occurs, even in characteristic two.

## A bound independent of the construction

Write $r=\lceil n/2\rceil$ and take any [essential cover][def] with $r+1$ rows over any field. Mark a row $H$. Multiply the residuals of the other $r$ rows and [reduce powers on the cube][product]. The resulting multilinear polynomial $P$ is nonzero exactly at the vertices private to $H$, meaning those satisfying $H$ alone. At least one exists by irredundancy.

Let $a x_S$ be a highest-degree term, of degree $d\le r$. Fix the bits outside $S$ arbitrarily. The coefficient of $x_S$ remains $a\ne0$, so at least one assignment inside $S$ gives a nonzero value. This follows by taking the alternating sum over those bits. Thus there are at least $2^{n-d}\ge2^{n-r}$ private vertices.

At equality $d=r$ and there is exactly one such assignment $v(u)$ for each vector $u$ of the free bits. On that slice the polynomial is a multiple of the indicator of $v(u)$, by uniqueness of multilinear interpolation. The coefficient of $x_{S\setminus\{i\}}$ is therefore $a(v_i(u)-1)$. This coefficient is affine in $u$ since the degree is at most $r$. So each dependent bit is an affine function of the free bits. In characteristic other than two, a Boolean-valued affine function is constant, one free bit or its complement. After possibly complementing the output its constant term is zero, so each nonzero coefficient is one and two such coefficients would give the value two.

## All completions with at most two variables in each unmarked row

Every variable occurs in at least two rows. Otherwise flipping it at a private vertex of its only row would uncover a point. Thus the $r$ unmarked rows together involve all $n$ variables. For even $n$ they form disjoint pairs. For odd $n$ there is either one singleton or one three-bit path of two pairs sharing a bit, with disjoint pairs elsewhere.

Each pair has a bit occurring in no other unmarked row. Its coefficient in $H$ is nonzero. Fix the other bit of the pair at either value and arrange that every other unmarked row misses. This is possible even on the path because the other edge excludes at most one choice of its outer bit. If the pair equation missed both choices of its own outer bit, $H$ would have to hold at both, impossible. Hence the pair equation contains one point for each fixed value, and they form a diagonal since both coefficients are nonzero.

Complement bits so that the pair equations are $x=y$ and the singleton, if any, is $x=0$. This works simultaneously because there is no cycle. **The possible last equations are precisely**

$$
\sum_{i=1}^r w_i D_i=0,\qquad w_i\ne0,
$$

where $D_i=x+y-1$ on each pair and $D_i=x-1$ on a singleton. Indeed, the Boolean points missing all unmarked rows span the affine space cut out by $D_i=0$. Each pair component, including the path, has one free bit that can be varied independently. A singleton is fixed. Consequently $H$ is a linear combination of these equations. Each weight is nonzero by looking at an outer bit or the singleton. Cancellation at the middle of the path is harmless.

Conversely each pattern of which unmarked equations hold has exactly $2^{n-r}$ vertices, by choosing one initial bit per pair component and propagating the specified equalities and inequalities. When none holds, $H$ is the only hit. When just one holds, its deficit is $1$ or $-1$ and the others vanish, so $H$ misses. This proves essentiality and the claimed private counts. [Lean's padding by zero][pad] is the singleton case with all weights one. From $2r$ to $2r-1$ bits each of these patterns loses just the choice of the final pair's initial bit.

The restriction on the other rows matters. In four real variables take
$$
x=y,\qquad z-w+2(x+y-1)=0,\qquad z+w-1+2(x+y-1)=0.
$$
When $x=y$ both other equations miss. Otherwise they partition the square of $(z,w)$. Thus this minimum cover has private counts $8,4,4$.

## Independent checks

[The script](pairing.py) enumerates hyperplanes up to scaling over the fields of orders 2, 3 and 5. It checks all marked covers of the stated size through dimensions 5, 4 and 4 respectively, then checks every completion of small rows through dimensions 6, 6 and 5. It compares actual last rows with the formula and checks the affine description at equality. Coordinates are labeled, unmarked rows unordered.

For field size $q$, the number of such sparse marked completions is $(q-1)^{r-1}$ times $n!/r!$ for even $n$ or $2r\,n!/(r-1)!$ for odd $n$. Each layout gives two diagonal or singleton choices per row, then nonzero weights up to a common scale. In odd dimension the singleton contributes $2n!/(r-1)!$ layouts including orientations. The path contributes $r-1$ times as many by choosing a center and two unordered neighbors, then pairing the remaining bits. These counts are a second check in the [log](pairing.log). The general proofs here are written arguments.

~~~sh
python3 -B pairing.py | diff -u pairing.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L7-L20
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/UpperBound.lean#L61-L108
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L20-L45
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/two.tex#L9-L11
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/UpperBound.lean#L19-L42
