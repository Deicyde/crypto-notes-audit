# Note 170 · Each grid crossing contributes at most four to a matrix rank

Use the [board hypotheses and labels from Planar.md](Planar.md#1-what-an-affine-boolean-assignment-can-see). Let $t$ count graph vertices of degree four. Every degree-one [interpretation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Ranks.lean#L40-L72) of the odd-total parity clauses on a simple planar graph of maximum degree four requires

$$
t\ge\left\lfloor\frac{m-1}{2}\right\rfloor\left\lfloor\frac{n-1}{2}\right\rfloor.
$$

For $m/n\to1$ a second bound gives $t\ge(4/9-o(1))n^2$. This applies to the paper’s [actual sequence of parity boards](Planar.md). Both estimates are necessary conditions. Only separation of degrees one and two requires excluding the case $t=0$.

## Localize the crossing parity

Use arithmetic modulo two throughout the argument about crossings. As in [equation (1)](Planar.md#2-how-local-constraints-fit-together), edges carry subsets of single stars, and at each graph vertex $z$ their symmetric difference is the sum of its active stars. Each star is active at an odd number of vertices.

Place distinct new points for the $m+n$ centers in convex position, rows first. At each activation draw an extra arc from the appropriate new point to $z$ carrying the **whole** star. Thus the chain for a cell $ij$ now has boundary exactly the two new points $i,j$. Use small disks around graph vertices, with the incident edges and extra arcs meeting the boundary in distinct positions. Inside each disk, each cell occurs on an even number of incoming ends. Pair them arbitrarily by chords. Work in general position, keeping bundles of cells together outside the disks. Cells on one end always share a row or a column.

Fix triples $R,C$ of rows and columns. Count crossings between chains of independent cells of this subboard, once per unordered pair. The parity is 1 by [replacement with straight chords](Planar.md#3-every-three-rows-and-three-columns-require-a-crossing). Crossings outside the disks contribute zero. Each involves an added whole star, and any opposing cell is independent of zero or two selected cells in that star. Thus, writing $F_z(R,C)$ for the parity inside disk $z$,

$$
\sum_z F_z(R,C)=1. \tag{2}
$$

Inside a disk list the ends in cyclic order, cut at an arbitrary point. For independent cells $a,b$ the crossing parity is the number modulo two of occurrences of $a$ before $b$. Indeed for each chord of $a$ it is the number of endpoints of $b$ between its ends. The two cells never share an end.

## Two small alternating forms suffice at each disk

For vectors $x,y$ of bits indexed by one side of the board define

$$
D_R(x,y)=\sum_{i\ne k\in R} x_i y_k
$$

over **ordered** distinct indices. Define $D_C$ similarly. We show that each nonzero $F_z$ is a single product of one such form on each side. Write $e_i$ for a coordinate vector.

If the original labels lie in a single star, the active stars also lie there by (1) and uniqueness of the short star expansion. There are no independent crossings. Otherwise the [local classification](Cover.md#each-crossing-has-a-fixed-pair) leaves two possibilities.

1. **Two original ends in each of two stars.** This includes the three-center case. There the single centers meet at the cell outside the repeated center’s star. The one parallel to the repeated center has just this singleton label and can be reassigned to the other single center. Neither single center is active. In the two-center case a three-one split would have the single center inactive and no cell outside the repeated star.

   For any cell in just one of the two stars, its occurrences in that group of ends are determined by one bit, membership in the first original end. Membership in the second is that bit or its complement, according as the optional full-star end is absent or present. A shared intersection cell cannot participate in an independent pair here. Thus the local crossing parity of a cell from each group is a function of their two bits, say $a+bx+cy+dxy$.

   For two row stars $i,k$, let $x,y$ record these bits along their columns. When both rows are selected, summing over the six ordered distinct columns kills the constant and linear terms. The result is
   $d D_R(e_i,e_k)D_C(x,y)$. Two column stars work symmetrically. For a row $i$ and column $j$ write $x$ along the row and $y$ along the column. If both centers are selected the four choices among the other two rows and columns leave only $d D_R(e_i,y)D_C(e_j,x)$. Values at the shared intersection do not enter.
2. **Four distinct centers.** All cells are in a single two-by-two rectangle. Both independent pairs of that rectangle require both rows and both columns. Thus the answer is a bit times $D_R(e_i,e_k)D_C(e_j,e_l)$.

## Rank and support size

Restrict $R$ to triples containing a fixed row 0. Regard the other two coordinates $i,k$ as matrix indices, setting the diagonal to zero. Then $D_R(x,y)$ gives the matrix with entries

$$
(x_i+x_0)(y_k+y_0)+(y_i+y_0)(x_k+x_0).
$$

It has rank at most two. Do the same for columns. Each local product in (2) gives a Kronecker product of rank at most four. It vanishes for degree below four. The right side becomes the Kronecker product of the all-ones-off-diagonal matrices of orders $m-1,n-1$. Such a matrix of order $s$ has rank $2\lfloor s/2\rfloor$ over the binary field since its only possible nonzero kernel vector is the constant one, which works exactly for odd $s$. Rank subadditivity proves the first estimate.

Alternatively count triple pairs with nonzero local contribution. On a side of size $s$, the largest possible support of $D$ with two coordinate vectors is $s-2$. With one it is $H(s)=\lfloor(s-1)^2/4\rfloor$, by choosing one of the remaining positions from each of two bit classes. With unrestricted $x,y$, the three pairs $(x_i,y_i)$ must be distinct, by the displayed determinant formula. Thus the maximum $W(s)$ is the sum of the four triple products of four balanced class sizes totaling $s$. Moving one element from a largest to a smallest class when they differ by two or more cannot decrease that sum.

All triple pairs need a nonzero contribution, so

$$
t\ge\frac{\binom m3\binom n3}{\max\{(m-2)W(n),(n-2)W(m),H(m)H(n)\}}.
$$

Since $W(s)\sim s^3/16$ and $H(s)\sim s^2/4$, the near-square estimate follows.

[The checker](crossings.py) exhausts both the five-by-five and six-by-five normalized nonempty support quadruples compatible with (1), testing all cyclic orders up to reflection including the extra arcs. It also computes the full sum (2) on two routed grids. Run `python3 -B crossings.py` and compare [the log](crossings.log).
