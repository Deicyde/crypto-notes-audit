# Note 213 · How close can an incomplete pool come to Theorem 5.2?

**For finite abelian 2-groups, the count drops by two whenever the quotient has order at least four.** For every proper subgroup $L$ count the entries outside it, with repetitions. Put $K=G/L$ and write $d(K)$ for the sum of the cyclic orders minus the number of summands. [Theorem 5.2][paper] and its [Lean statement][formal] require $2d(K)-1$ entries. The following bound also guarantees that the subset sums fill $G$.

$$
\max\{1,2d(K)-3\}.
$$

This is sharp as a uniform subtraction from $2d$. In $C_4\times C_2$ the published count at the zero subgroup is seven. Five suffice under the new tests, and four can miss a target. For every $r\ge1$ there is a generating pool in $C_4\times C_2^r$ that falls one short of the new count at $L=0$, passes the strengthened test at every other proper subgroup, and misses exactly one target. The [earlier criterion](../../note-213/Mixed.md) gives the published count when a cyclic summand has order two. The new argument tests the last counting step of the proof and leaves the original conclusion intact.

## Why a product one factor short is enough

Call a set aperiodic if only translation by zero preserves it. Suppose a target is missing and let $L$ be the subgroup of translations preserving the set of subset sums. Pass to $K=G/L$ and discard zero images. The projected sums are incomplete and aperiodic because the original sums are a union of whole $L$-cosets. The pool generates $K$ since every proper subgroup of $G$ misses at least one entry.

Apply [Proposition 5.5][split] to this projected list. The first part has sums equal to a subgroup, which therefore preserves the sums of the entire list. Aperiodicity and the removal of zeros force this part to be empty. The remaining two lists $A,B$ both have nonzero products of factors $X^v-1$ over $\mathbb F_2$. Write $d=d(K)$. By [Olson's lemma and the full-length argument][olson], either list of length at least $d$ would fill $K$. The case $d=1$ follows already from generation. For $d\ge2$, the new count forces, after sorting,

$$
|A|=d-1,\qquad |B|\ge d-2.
$$

Here the [published proof][finish] would have a list of length $d$. Instead, let $f$ be the coefficient function of the product for $A$. Every second translation difference is zero by [the difference formula][difference] and Olson's lemma. Thus $f(x+v)-f(x)$ is constant in $x$ for each $v$, so $f-f(0)$ is a homomorphism to $\mathbb F_2$. If $f$ is constant, its nonzero value [certifies every target][support]. Otherwise its support is one coset of an index-two subgroup $H$. Any entry of $B$ outside $H$ would supply the other coset by translation. Hence $B$ lies in $H$, and $A$ generates $K$ since its sums contain a whole $H$-coset and the two lists together generate.

The product for $B$ remains nonzero in the subgroup ring, whose basis elements stay distinct in the larger ring. If $d(H)\le d-2$, then $B$ fills $H$ and $A$ hits both its cosets. In the remaining case **$H$ is a direct summand and $d(H)=d-1$**. Indeed, among cyclic generators mapping nontrivially to $K/H$, choose one of smallest order $2^a$. Subtract it from each other generator with nonzero image. This invertible change respects their orders. The kernel replaces just the chosen summand by its doubles, decreasing $d$ by $2^{a-1}$. Only $a=1$ remains.

Now $B$ either fills $H$ or, by the same argument one factor short, its sums contain a coset of an index-two subgroup $J$ of $H$. In the second case $K/J\cong C_2^2$ by the direct splitting. As $A$ generates, its subset sums meet every class modulo $J$. Adding the coset supplied by $B$ fills $K$, again a contradiction.

## One missing target in unbounded rank

Take two copies of each of $(1,0),(1,e_1),\ldots,(1,e_r)$ in $C_4\times C_2^r$, with $e_i$ the binary coordinate vectors. Here $d=r+3$ and the length is $2d-4$. For a target whose binary part is all ones, each $(1,e_i)$ must occur once. The only missing point is

$$
(r+3\bmod 4,\ \mathbf 1).
$$

Indeed, any zero binary coordinate allows a choice of zero or two copies there, which together with the two copies of $(1,0)$ gives all four first coordinates. A singleton complement implies aperiodicity.

In any nontrivial elementary quotient of rank $s$, each copy of the generating list contributes at least $s$ outsiders, so the count holds. In a proper quotient of exponent four, every entry remains nonzero since all their doubles coincide and generate the doubles of the group. The quotient has type $C_4\times C_2^{s-1}$ with $s\le r$, so its requirement is $2s+1\le2r+2$. Thus no smaller quotient explains the failure.

## Independent check of the extremal pools

A pool with aperiodic sums and zeros removed cannot contain an element of order two, since that element would preserve the sums. In this family negate entries if needed to make every first coordinate one. Each negation only translates the sumset. For $n$ entries $(1,v_i)$ that generate, the binary matrix with columns $(1,v_i)$ has rank $k=r+1$. Let $W$ be its kernel. Each fiber modulo two consists of selections $y+W$. The first coordinate of a selection is its weight modulo four. For $w\in W$ of necessarily even weight,

$$
|y+w|-|y|\equiv |w|-2\langle y,w\rangle\pmod4.
$$

Exactly one of the two lifts of this fiber is missing if and only if $\langle y,w\rangle=|w|/2\pmod2$ for all $w\in W$. The right side is linear precisely when all pairs of vectors in $W$ are orthogonal, by expanding the weight of a sum. In that case the solutions form a translate of $W^\perp$, consisting of $2^{2k-n}$ fibers since $W\subseteq W^\perp$. Otherwise no targets are missing. This independently gives the bound $n\le 2k$ for failure and exactly one missing target at equality.

[Python replay](period.py) with `python3 -I -B period.py` gives [these counts](period.log). It enumerates reachable aperiodic sumsets for all eleven nontrivial abelian 2-groups of order at most 16. A period cannot disappear on adding an entry. It also compares the formula against direct subset sums for 16,949 normalized generating multisets through $r=3$ and length $2k+1$, and checks the explicit family through $r=13$. For $r=3$ exactly 57 normalized generating multisets at length eight miss a target, one with all entries distinct. The general proof here is by hand and uses the upstream splitting proposition.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L9-L18
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Statements.lean#L79-L84
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L78-L89
[olson]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/Olson.lean#L145-L160
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L95-L112
[difference]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L28-L30
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L49-L62
