# Note 218 · Can the last unit in the lower bound fail?

**An odd-dimensional counterexample to Theorem 1.1 would also break the weaker, even-dimensional bound.** There is a direct reduction. It needs neither the protected row of Note 214 nor the intersection argument used to choose that row. The [one-variable discrepancy in finding 76](README.md#does-the-boundary-admit-spurious-covers) does not affect the minimum.

## Which step is in question?

The [paper][last] first obtains $n\le 2m-1$ for an essential cover by $m$ equations. At $n=2r-1$ this allows $m=r$, whereas the [main claim][paper] requires $m\ge r+1$. The paper gains the last unit by protecting one row in a matrix decomposition. [The formal proof][import] imports the full counting criterion of Note 214. The [earlier check](../214/Protection.md) justified protection by a determinant identity. Here we check whether the main theorem could survive even if we had **only** the weaker bound.

## Double the variables and save one equation

Take two essential covers on disjoint blocks of bits. Mark any one equation in each. Write the marked equations as $f(x)=0$ and $g(y)=0$, with the constant terms included. Keep all unmarked equations, and replace the marked ones by the single equation

$$
f(x)+g(y)=0.
$$

Check each of the [formal requirements][definition].

* If all the retained equations miss $(x,y)$, both marked equations must hold separately. Hence the new equation holds.
* A vertex private to a row satisfies that row alone. Two private vertices of the marked rows give a private vertex for the new row. Conversely, any vertex private to the new row must project to private vertices of the two marked rows.
* For a retained row on the left, take one of its private vertices and pair it with a private vertex of the marked row on the right. Then $f(x)\ne0$ and $g(y)=0$, so the new equation misses the pair. The right side works the same way. Other pairs might exhibit cancellation, but the witnesses above cannot.
* The new normal is the concatenation of the marked normals. Every coordinate used by either is retained, and every row still defines a proper hyperplane. Private vertices exclude coincidences even as sets of cube vertices.

Apply this to two copies of a cover of dimension $n$ and size $m$. The new cover has dimension $2n$ and size exactly $2m-1$. The weak bound in even dimensions gives

$$
2n\le2(2m-1)-1=4m-3.
$$

The left side is even, so $n\le2m-2$. Together with the [pairing construction][pair], this gives the exact minimum in [all three formulations][goals]. At $n=1$ the construction uses the distinct equations $x=0$ and $x=1$.

**Why the weak bound is available.** If every nonempty set of $k$ rows uses at least $2k$ coordinates, duplicate the rows and match them to different coordinates by Hall’s theorem. Apply [ordinary splitting][split] to these matched columns. A nonsingular determinant cannot remove both copies of a row. Expand away any extra rows from the remaining nonzero permanent, keeping a nonzero minor at each step. The resulting squarefree coefficient survives in the [product of the affine residuals][term], so the family cannot cover the cube. Thus every cover has a nonempty block of $k$ rows using at most $2k-1$ coordinates. The [freezing proof][freeze] now adds at most $2k-1$ new coordinates per block until all rows have been taken. This gives $n\le 2m-1$ before doubling. This argument still relies on ordinary splitting.

## What the operation does not preserve

The [separate condition of Sauermann and Xu][strong] requires, for every vertex and every coordinate, some equation through the vertex that uses the coordinate. Take two copies of the dimension-one cover and mark the equations setting the bit to zero. Each original cover satisfies this condition. The joined cover is

$$
x=1,\qquad y=1,\qquad x+y=0.
$$

At $(0,1)$ only $y=1$ holds. The first coordinate has no witness. The joined cover is essential, so the distinction matters.

## Recovering the local step too

One can still recover the [sharp counting criterion][criterion] from the version asking for $2k$ spare values. This time the marked row must be chosen carefully.

Let $w(S)$ be the sum of [list sizes minus one][spare] over coordinates used by a row set $S$. Suppose $w(S)\ge2|S|-1$ for every nonempty $S$. When equality holds call $S$ tight. The intersection of two tight sets must be nonempty and tight. Indeed, $w$ is submodular since it counts the weight of a union. For tight $A,B$,

$$
w(A\cap B)+w(A\cup B)\le 2|A\cap B|+2|A\cup B|-2.
$$

The lower bounds on the two summands force equality, excluding an empty intersection because $w(\varnothing)=0$. Mark a row in every tight set, or any row if none is tight. The empty system needs no mark and any list selection works.

Make two disjoint copies with the same lists and merge the two marked equations as above. A subset omitting the merged row has at least two spare values per row on each side because neither side is tight. A subset containing it, with $a,b$ other rows on the two sides, has at least

$$
(2(a+1)-1)+(2(b+1)-1)=2(a+b+1)
$$

spare values. Apply the weaker criterion. A point missing every new equation misses the marked equation in at least one block since $f(x)+g(y)\ne0$. That block alone solves the original problem. For example, for the two left sides $x$ and $y+z$ with binary lists, marking the second would leave a singleton using just one coordinate. Marking the first works.

This proves the sharp implication for arbitrary nonempty finite lists whenever the weaker criterion holds on the doubled instances. For binary lists it recovers [Lemma 2.1][lemma], which also supports the [original separate proof][separate] for the stronger condition. This route retains the tight-set argument. The direct proof of the minimum above does not need it.

## Reproduction and limits

From this directory run

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Double.lean
python3 -I -B families.py
~~~

[Double.lean](Double.lean) uses a marked row indexed by `none`. It represents a row by its residual and the change in that residual when one bit is switched from zero to one. Over a field this is precisely an affine function on the cube, by switching on the desired bits from zero. The [ten reports](Double.log) include the join, distinctness, preservation of affine increments, cardinalities and the reduction from the weak bound. Lean also checks the projection and the two numerical steps for the local criterion. The correspondence with the source, ordinary splitting argument and general list application are written proofs. This check imports Std and does not rebuild the upstream projects.

[The finite test](families.py) checks the integer pairing examples through dimension seven and independently enumerates the [earlier positive-characteristic controls](boundary.log) at their first failures. It tests every pair of marked rows within each family. All four doubles modulo two and 1,224 doubles modulo three violate the weak bound in even dimension, as predicted outside characteristic zero. Every subset in those doubled families even meets the $2k$ support test. Separately, the [log](families.log) checks all multisets of $2m-1$ unit support credits on up to four indexed rows, each credit belonging to a nonempty row set. Every mark passing the doubled test belonged to all tight sets, and conversely.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L8-L12
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L14-L20
[last]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/two.tex#L19-L25
[term]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/two.tex#L9-L13
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L20-L45
[goals]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Main.lean#L21-L34
[import]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/CrowdedSet.lean#L31-L39
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/grow.tex#L3-L11
[freeze]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/grow.tex#L39-L47
[strong]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L48-L52
[separate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L37-L58
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L56-L63
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L38-L47
[spare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L72-L85
