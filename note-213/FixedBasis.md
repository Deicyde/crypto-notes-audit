# Note 213 — sharp finite cutoffs over the three-element field

**Computer-assisted result in ranks one through four.** Let $1\le n\le4$ and take a finite multiset of vectors in $\mathbb F_3^n$. Suppose that for every subspace of codimension $r\ge1$, at least $3r-1$ occurrences lie outside it. Fix **any specified basis** among the positions. It can be extended by $n$ other positions to a product of linear forms whose $x_1^2\cdots x_n^2$ coefficient is nonzero. These $2n$ positions alone have every vector as a subset sum.

Consequently, in these dimensions every pool of three bases still covers after any one occurrence is deleted. Each basis contributes at least $r$ outsiders, so after the deletion at least $3r-1$ remain. The fixed basis can be chosen among the survivors. The condition at the zero subspace is sharp in every tested dimension.

This is a finite extension of [Note 213, Theorem 6.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L7-L13), established with an independent exhaustive check. It does not resolve [the question about three bases in arbitrary dimension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/open.tex#L9-L13).

## Reduction to exactly $3n-1$ positions

The hyperplane condition implies that the pool spans. Fix a basis of positions $A$, and call the other occurrences extras. For a subspace $U$ let $d(U)$ count all outsiders and set $b(0)=0$, $b(r)=3r-1$ for $r>0$. A tight subspace has $d(U)=b(\operatorname{codim} U)$.

Intersections of tight subspaces are tight. Indeed for any two subspaces $U,W$,

$$
d(U)+d(W)\ \ge\ d(U\cap W)+d(U+W).
$$

This follows occurrence by occurrence. The reverse inequality holds for the corresponding $b$ values because the codimensions have the same sum and the two on the right are farther apart. Explicitly the successive differences of $b$ are $2,3,3,\ldots$. Tightness on the left and the required lower bounds on the right force equality throughout.

Delete extras while preserving the bounds. If no extra can be deleted, each extra is outside some tight subspace. Their intersection is tight and excludes all extras. If it has codimension $r>0$ then the fixed basis supplies at least $r$ outsiders, leaving room for at most $3r-1-r\le2n-1$ extras. If the intersection is the whole space there are no extras. The zero subspace requires at least $3n-1$ nonzero positions, so the process ends with exactly $2n-1$ extras and no zeros. This reduction keeps the specified basis.

## What is checked

Choose coordinates making the fixed basis the variables $x_1,\ldots,x_n$. This preserves the nonvanishing of the top product because the ideal $(x_1^3,\ldots,x_n^3)$ is invariant under invertible coordinate changes by [Frobenius](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L15-L19). Since the fixed basis contributes $x_1\cdots x_n$, the desired condition is exactly that some $n$ extra positions have a nonzero permanent. Their $x_1\cdots x_n$ coefficient is the sum of the products of entries over bijections between columns and rows.

Rescale each nonzero extra so its first nonzero coordinate is one. This does not affect subspace counts or permanent nonvanishing. The argument uses the original columns for the subset-sum conclusion. By [the paper's group-ring calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/consequences.tex#L7-L17), the product of their differences is then a nonzero constant multiple of the sum of all group elements. Expanding it proves coverage.

The independent [C++17 checker](fixed_basis.cpp) enumerates all nondecreasing lists of extras on the $(3^n-1)/2$ projective directions. Repetitions are allowed, and all choices of factors use distinct positions. No quotient by a further symmetry group is used.

* It generates every subspace as an intersection of hyperplanes. For $n=4$ there are 212, including the whole space and zero. The zero subspace is handled by the prescribed length. At length one below the cutoff it is the only test intentionally omitted.
* For every sorted $n$-tuple of extra directions it computes the permanent modulo three by assigning each column in turn to a still unused row. For each prefix of a pool it tracks all columns that complete some earlier $n-1$ positions to a witness.
* A branch ends early if the one-dimensional subspace count already fails or a permanent witness is found. The skipped completions are counted exactly by combinations with repetition. Every remaining leaf is checked against all larger proper subspaces.
* The four disjoint outcome counts must sum to the full number of multisets. An early permanent witness is sufficient to discharge the implication, so those branches need not also satisfy every subspace count.

| Dimension | Critical total length | Multisets of extras checked | Eligible failures | Failures one below the cutoff, retaining lower-rank tests |
|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 0 | 1 |
| 2 | 5 | 20 | 0 | 1 |
| 3 | 8 | 6,188 | 0 | 9 |
| 4 | 11 | 53,524,680 | 0 | 532 |

The final column counts failure to extend the fixed basis. An independent example below fails even the subset-sum conclusion.

## Sharp example in all dimensions

For any $n\ge1$, take one occurrence of $e_1$, and for each $j=2,\ldots,n$ take

$$
e_j,\qquad e_1+e_j,\qquad e_1-e_j.
$$

There are $3n-2$ positions. Any nonzero proper subspace of dimension $h$ contains at most $3h-2$ of them. If it contains $e_1$, it contains a whole triple precisely when it contains $e_j$ and otherwise contains none of that triple. It can contain at most $h-1$ triples. If it excludes $e_1$, projection along $e_1$ is injective there. Each triple contributes at most one position, and the represented coordinate directions are independent after projection, so there are at most $h\le3h-2$ occurrences inside. Thus every positive-dimensional proper subspace has at least $3r$ outsiders, exceeding its requirement.

To get coordinate $-1$ at every $j\ge2$, exactly one of $e_1+e_j,e_1-e_j$ must be chosen. Otherwise only $0$ or $1$ is possible there. The first coordinate is then either $n-1$ or $n$ modulo three. The target $(n+1,-1,\ldots,-1)$ is missed. Appending sufficiently many copies of independent complementary coordinates embeds this obstruction at any specified codimension $r$ by projecting onto the $r$-dimensional example.

## Reproduction

Compile and run with assertions enabled.

```sh
clang++ -std=c++17 -O3 fixed_basis.cpp -o fixed_basis
./fixed_basis | diff -u fixed_basis.log -
```

The [log](fixed_basis.log) includes the extra check at length $3n$, which accounts for 314,457,495 multisets in dimension four. These finite computations concern $\mathbb F_3$, and are separate from the upstream Lean proof.
