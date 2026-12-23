# Note 213 — three bases suffice through dimension five in characteristic three

For $q=3$ the [full-product criterion](Products.md) can be strengthened again. Over **any field of characteristic three**, it suffices that every codimension-$r$ subspace of an $n$-dimensional space of forms misses at least

$$
 B_1=2,\qquad B_2=5,\qquad B_3=8,\qquad B_r=4r-5\quad(r\ge4)
$$

occurrences. Some $2n$ distinct positions then have nonzero product modulo the cubes of the variables. Three bases supply $3r$ outsiders, meeting $2,5,8,11,15$ through dimension five. Thus three bases suffice for subset sums in $\mathbb F_3^n$ through dimension five by the [group-ring passage](Products.md#consequences-for-groups-and-small-parameters). In dimensions two through five this number is optimal by [the two-basis counterexample](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/open.tex#L3-L7). At rank six the new condition asks for $19$, while three bases guarantee $18$. This does not resolve the [unrestricted question](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/open.tex#L9-L13).

This is a further paper proof, using the [same algebra](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L15-L19) and the [first-gap argument](Products.md#stop-at-the-first-gap). Here a product is full on a subspace of dimension $d$ if all its factors are in that subspace and its product is nonzero of degree $2d$.

## Reduction to a possible failed quotient

Proceed by induction on $n$. The cases $n\le3$ are in [Products.md](Products.md). If no gap occurs, [the lifting argument](Products.md#lifting-without-reusing-positions) works unchanged. At a gap, the positions above it meet the same exterior counts in the quotient $K$, by preimages. If $r=\dim K<n$, induction gives the required full product there. Otherwise $r=n\ge4$. Suppose no full product exists in $K$.

Two consequences will be used repeatedly.

1. No nonzero proper subspace $Y$ of $K$ has a full product from the family. Otherwise the family projected to $K/Y$ satisfies the lower-dimensional criterion, and a full product in that quotient uses no positions in $Y$. Multiplying the two gives a full product in $K$. The top monomial of $Y$ kills every contribution from a further $Y$ variable.
2. Every hyperplane misses at least four positions. If a hyperplane misses at most three, then each codimension-$s$ subspace inside it misses at least $B_{s+1}-3\ge B_s$ of its positions. Induction inside the hyperplane contradicts the first consequence.

Form the two disjoint products $P,G$ as in [the quotient construction](Products.md#completing-the-product-in-the-gap-quotient). First one product survives in $K$ and the other modulo the last moving form $v\ne0$. Greedily transfer factors from the second to the first while the latter survives. Thus $P$ is nonzero, all factors of $G$ kill $P$, and $G$ still survives modulo $v$. We have

$$
 \deg P=2r-a,\qquad \deg G=2(r-1)-b,\qquad a\ge1,\quad b\ge0,\quad a+b\le3.
$$

The factors of $G$ span a hyperplane $W$. Indeed $G$ has degree at least $2(r-2)$, and if its span were smaller than a hyperplane it would have to be full on a subspace of dimension $r-2$, which is excluded. The span is proper since it annihilates $P$ below top degree. If $b=0$, $G$ is already full on $W$. Thus $b=1$ or $2$.

Write $C$ for the positions of $P$ in $W$. There are $h\ge4$ positions of $P$ outside $W$. Normalize these to $x+M_i$, with $x\notin W$ and $M_i\in W$. The single factors in $C$ and the pair differences $M_i-M_j$ span $W$ whenever the corresponding positions of $P$ span $K$. This follows by subtracting one fixed normalized outsider from each other outsider. We will complete $G$ in $W$ with $b$ such multipliers, using disjoint positions and leaving at least two untouched outsiders. As [before](Products.md#completing-the-product-in-the-gap-quotient), multiplying by two of those outsiders and expanding the differences will then give a genuine full product.

As $b\ge1$, we have $a\le2$. The positions of $P$ span $K$, since a product of degree at least $2r-2$ in a proper subspace would have to be full there. If $b=1$, a single available multiplier extends $G$ nontrivially and consumes at most two positions. This proves the result in that case.

## Two multipliers

Now $b=2$, $a=1$ and $|P|=2r-1$, where $|P|$ counts factors. Deleting any single position of $P$ preserves its span, since the remaining nonzero product would otherwise be full on a hyperplane. If any member of $C$ multiplies $G$ nontrivially, take it. The remaining options still span $W$, so we may take a second multiplier consuming at most two outside positions and finish.

Assume therefore that all of $C$ kills $G$. Then $\dim\operatorname{span} C\le r-3$. To see this, if $C$ contains $r-2$ independent forms spanning $Y$, multiplication by each of these forms kills $G$. In adapted coordinates every surviving monomial of $G$ contains the square of each of these variables. Since $\deg G=2(r-2)$, $G$ is a nonzero scalar multiple of the top monomial of $Y$. But some factor $w$ of $G$ lies outside $Y$, as its factors span $W$. Quotienting by $w$ kills $G$ while leaving the algebra on $Y$ embedded, a contradiction.

It follows that $|C|\le2(r-3)-1$, since equality with $2(r-3)$ would give a full product in a proper subspace. Thus $h\ge6$. There are enough outsiders even if both multipliers use pairs. The issue is retaining the span after the first pair.

**Pairs whose deletion lowers rank are disjoint.** For such a pair $\{i,j\}$ choose a nonzero functional vanishing on all remaining positions of $P$. It must be nonzero on both $i,j$ since deleting just one position preserves the span. If another such pair were $\{i,k\}$, the two functionals would be independent by their values at $j,k$. The remaining $2r-4$ positions outside the triple would lie in their common kernel of dimension $r-2$. Their nonzero product would be full there, which is excluded.

Take a difference $M_i-M_j$ multiplying $G$ nontrivially. One exists because all the singles kill $G$. If deleting its positions would lower rank, take any third outsider $k$. At least one of $M_i-M_k$ and $M_j-M_k$ multiplies $G$ nontrivially, since their difference works. Both replacement pairs preserve rank by disjointness. In either case take a successful first pair preserving rank. The remaining options span $W$, so take a successful second multiplier. At least $h-4\ge2$ outside positions remain. The expansion described above now contradicts failure and completes the induction.

The dimension-five conclusion follows from the proof. The [finite checks](forms.py) cover smaller ranks and do not enumerate dimension five.
