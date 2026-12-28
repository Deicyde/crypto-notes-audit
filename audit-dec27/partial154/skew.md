# A limitation of convex certificates using skew matrices

Here is a separate test of how one might represent matching values. A zero price is possible exactly when the free edges contain a perfect matching. A real skew-symmetric matrix supported on a graph can be invertible exactly when the graph has a perfect matching. One direction uses a signed matching matrix. For the other, in the determinant expansion, permutations with any odd cycle cancel by reversing the first such cycle in a fixed ordering, with fixed points already giving zero. The remaining even cycles supply a matching. The issue is whether a few **convex** sets of uniformly invertible matrices could serve all choices of free edges.

Fix $k\ge1$ disjoint blocks of three left and three right vertices. A pattern chooses one bipartite perfect matching on each block. For a convex family of real skew matrices of order $6k$, suppose the smallest singular value of every member is at least $\gamma>0$. The family covers a pattern if some member $T$ satisfies
$$
  \sum_{\{i,j\}\text{ outside the pattern},\,i<j}|T_{ij}| < \gamma .
$$
Here the sum runs over all unordered pairs outside the pattern, including pairs between blocks. The threshold may differ by family. Then each family covers at most $5^k$ of the $6^k$ patterns. At least $(6/5)^k$ families are necessary, and $\lceil(1+k\log 6)(6/5)^k\rceil$ suffice, using the natural logarithm.

## Why near-support is enough

Choose one witness for each covered pattern and truncate it to that pattern, setting all other entries to zero. The change in operator norm is less than $\gamma$ by the triangle inequality, since a unit skew pair has norm one. Every segment between two truncations is pointwise within operator distance strictly less than $\gamma$ of the corresponding segment between original witnesses. Convexity keeps the latter in the family. Thus the entire truncated segment is invertible.

After ordering the vertices, each block on the truncated segment is of the form
$$
  \begin{pmatrix}0&A\\-A^{\mathsf T}&0\end{pmatrix}.
$$
The determinant of each **individual** $3\times3$ matrix $A$ has constant nonzero sign. At either endpoint $A$ is a signed weighted permutation matrix. If the two matchings share an edge, its coefficient cannot change sign, since its row would vanish at the crossing. Hence each block has consistent signs on shared entries, and the signed determinant term is the same sign across all the block's covered permutations.

The product of the six possible determinant-term signs equals $-1$. Each entry sign occurs twice and three permutations are odd. Thus no six can all agree. At most five choices per block leave at most $5^k$ patterns. [Signs.lean](Signs.lean) proves the sign gluing and counting steps under these explicit hypotheses.

## Sharp capacity and a cover

On one block sign the diagonal negative and every other entry positive. Take the convex hull of the five signed permutation matrices other than the identity. Write $t_i$ for the weight of the transposition fixing $i$ and $x,y$ for the weights of the two cycles. They are nonnegative and sum to one. The determinant is
$$
 -t_1t_2t_3+\sum_i t_i(t_i+x)(t_i+y)
  +\prod_i(t_i+x)+\prod_i(t_i+y).
$$
The first product in the positive part cancels at least the negative monomial, leaving a lower bound of $\sum_i t_i^3+x^3+y^3\ge1/25$. The operator norm is at most one by convexity. The product of the three singular values therefore gives a minimum singular value of at least $1/25$. The skew block has the same minimum singular value.

Permuting the columns lets us omit any one matching. Taking independent products of the convex hulls and then the skew embedding gives a convex family covering exactly $5^k$ patterns, with zero off-pattern mass at the selected witnesses. For a random family omitting independent uniformly chosen matchings, a fixed pattern is covered with probability $(5/6)^k$. With $M=\lceil(1+k\log 6)(6/5)^k\rceil$ independent families, the expected number missed is at most $6^k\exp(-M(5/6)^k)<1$. Some such collection covers every pattern.

This gives the exponential rate for this particular certificate scheme. An arbitrary affine image of a spectrahedron need not supply any such uniformly invertible matrices. The argument is independent of the [local symmetry result](triples.md) and the paper does not assume this scheme.
