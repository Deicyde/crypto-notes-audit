# Note 218 · When does the minimum actually drop?

**For every field of characteristic $p=2,3,5$ and every $n\ge1$, the minimum size of an [essential cover][def] is $\min(p,\lceil n/2\rceil+1)$.** In particular the first failure of the real formula in characteristic five is at dimension nine. Its proof by doubling rows can already fail at dimension seven. This distinguishes failure of the method from failure of the conclusion. Neither is a counterexample to [the characteristic-zero claim][main].

The [pair construction][pair] works over any field. The [residue layers][layers] work over any extension of the prime field once $n\ge p-1$. Each weight from zero through $p-1$ occurs, so every layer has private vertices. These give the two upper bounds whenever needed. The work below is to **exclude earlier failures**, also for fields with extra coefficients.

## Reduce to one finite field

Suppose an essential cover with fewer than $p$ rows violates the real lower bound. Choose a counterexample in the smallest dimension, with $m$ rows. The [first-failure argument](../README.md) still applies with this row cap. Every time a smaller covered cube satisfies the support test
$|N(J)|\ge 2|J|-1$ for every nonempty row subset $J$, discard redundant rows and unused coordinates. The result is another violating essential cover with at most as many rows. Here $N(J)$ collects all coordinates with nonzero coefficients in those rows. Consequently $n=2m-1$ and every nonempty proper subset of $k$ rows uses at least $2k$ coordinates.

In fact **each such subset uses at least $2k+1$ coordinates**. If it used exactly $2k$, irredundancy would let us freeze all of them at values missing these rows. Each nonempty set of $h$ remaining rows still uses at least $2h-1$ coordinates, by applying the original test to its union with the frozen rows. This is a smaller covered cube passing the test.

Assign one marked row a single coordinate and every other row two, all distinct, from their respective supports. Hall's condition holds by the preceding inequalities. Now map each equation separately to the prime field, applying one linear functional over $\mathbb F_p$ to its coefficients and right side. Choose it to preserve nonvanishing of the one or two assigned coefficients. On their span send independent assigned coefficients to one, or send the first to one if they are proportional. Extend to the finite span of the row entries by completing a basis. Every old hit at a Boolean vertex is still a hit. The assigned columns still certify the support test, even if some other entries disappear.

A smaller obstruction over the prime field would also work over the extension by inclusion. Thus in the same first dimension we may take a prime-field essential counterexample with the same row cap, and the stronger $2k+1$ test applies anew. This reduction works for **every prime**. It only preserves coverage and a matching, so it requires no assumption that the full incidence pattern descends.

## Exclude the remaining small cases

One proper equation cannot cover both bits in dimension one. For $m\ge2$, **every single equation must meet every face obtained by fixing two coordinates**. Otherwise that face is covered by the other rows, each subset of which loses at most two coordinates and hence still passes the support test. That would contradict minimality. In dimension three each row must use all three bits. Over an odd prime the sums from two nonzero coefficients on two bits take at least three values, and the remaining bit gives just two. Hence some face misses the row. This settles characteristic three and leaves only $n=5,7$ in characteristic five.

[prime.py](prime.py) enumerates the equations over $\mathbb F_5$ on the equivalent sign cube, scaling the first nonzero coefficient to one. It stores each trace as a bit set and discards rows missing a two-coordinate assignment. It then searches for three or four rows covering the cube.

* With $r$ rows left, one must hit at least $1/r$ of the vertices still missing. Order the first choices accordingly and check the stronger support test on every proper subset already selected.
* First rows with equal right sides and the same multiset of coefficients up to individual signs are equivalent by coordinate permutations and sign flips. After fixing the first row, permute coordinates within its equal-coefficient groups and flip signs only where it has coefficient zero. These symmetries preserve the remaining search after renormalizing equations.
* Try every eligible third row when four are needed. For the last row intersect the lists of equations hitting each outstanding vertex. Check the support condition again on every proper subset.

There were 472 eligible rows in dimension five and 65,672 in dimension seven. In dimension seven, eight first choices led to 272 pairs after symmetry reduction and 248 third choices in total. No completion survived. We also disabled the second symmetry by replacing `second[second_key(f,s)]` with `second[s]`. The search then kept 3,823 pairs and 2,584 triples, again with no completion. Run `python3 -B prime.py` and compare [prime.log](prime.log). This is a written argument with finite enumeration, without a Lean proof of the new lower bound.

## An independent test before the last row

[rank.py](rank.py) evaluates each dot product directly on the sign cube and uses the same necessary support, face and coverage conditions. It groups first rows also by nonzero scalar multiples, scaling both sides. For a fixed first row, change coordinate signs to make every nonzero coefficient one or two, applying each change to the second row as well. Permute coordinates with equal resulting first coefficients. Where the first coefficient is zero, either sign remains available for the second coefficient. Thus equal sorted lists of aligned coefficient pairs and equal second right sides certify equivalence. Undoing the initial sign changes restores the fixed first row. These transformations preserve all the tests and any completion.

Dimension five leaves no pair. In dimension seven the five first choices give 152 pairs and 152 triples in total. For every triple the missed vertices have **affine dimension seven** over the field of five elements. Subtracting one missed vertex from the others and reducing the differences by Gaussian elimination gives seven pivots. No proper hyperplane can contain those vertices, even with unrestricted support. Run `python3 -B rank.py` and compare [rank.log](rank.log).

## Why the failure of splitting is inconclusive

Take four rows with all coefficients one on seven bits, with right sides zero through three in characteristic five. The [protected duplication step][duplicate] gives seven equal rows. A nonsingular block has size at most one, and both possible complementary permanents, $7!$ and $6!$, vanish. Yet the original four-row permanent on any four columns is $4!=4$ in this field, and every vertex of weight four misses all four equations. This is the [all-ones obstruction][ones] on an actual duplicated input. We make no claim that the minimum formula above holds at larger primes.

[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L20-L45
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L85-L95
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/UpperBound.lean#L81-L108
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/two.tex#L31
[duplicate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/two.tex#L21-L25
[ones]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/intro.tex#L38-L45
