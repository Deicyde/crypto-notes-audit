# Note 218 · Exactly which part of Note 214 does the minimum depend on?

**The one-variable issue in finding 76 does not change the minimum.** The more substantial dependency is the [counting criterion from Note 214](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L40-L47). We checked both directions. Over any fixed field, the lower bound for essential covers through dimension $N$ is equivalent to the criterion for lists of exactly two distinct values on at most $N$ variables.

In fact, if either assertion fails, in the **first** failing dimension there must be a cover by $m$ equations in $n=2m-1$ variables. Every nonempty proper set of $k$ equations uses **at least $2k$ variables**. Only the full family attains the threshold $2k-1$. The argument below does not require the permanent theorem, and does not establish the criterion for larger lists.

## What the two assertions say

* [Note 218, Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L7-L12) has minimum $\lceil n/2\rceil+1$ over the reals, for $n\ge1$. The [pairing construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/UpperBound.lean#L83-L108) supplies the upper bound over any field. The lower bound says that an irredundant cover by $m$ proper hyperplanes using all $n$ coordinates has $n\le2m-2$.
* In [Note 214's list condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L72-L85), two available values give exactly one spare value per coordinate. For an indexed family $C$ of equations, let $N(D)$ be the coordinates used by the rows in $D$. If every nonempty $D$ has $|N(D)|\ge2|D|-1$, the equations must miss some point of the grid. Replacing each coordinate by $a_i+(b_i-a_i)y_i$ sends the Boolean cube bijectively to the grid with lists $\{a_i,b_i\}$. Since $a_i\ne b_i$, every row support is preserved.

[The source proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/CrowdedSet.lean#L17-L39) specializes the lists to zero and one, then [enlarges a set of equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L19-L35). In the [freezing step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Freezing.lean#L37-L60), distinct equations can become equal. Taking an image can only reduce their count, so an upper bound of twice the frozen count minus two remains valid when lifting back.

## A two-way check using the first failure

**From a failed count test to a small essential cover.** If the rows cover despite all the support inequalities, discard rows until the cover is minimal by inclusion. The inequalities survive because they already hold on every row subset. The singleton tests exclude zero normals. Delete coordinates unused by the remaining rows. Coverage and private witnesses survive this projection. The resulting essential cover in $d$ coordinates has $d\ge2m-1$, so it violates the lower bound. This reduction never increases dimension.

**From a small essential cover back to the count test.** Let $n$ be the least positive dimension with an essential counterexample, and fix one of its covers $C$, with $m$ rows. Thus $n\ge2m-1$. Write

$$
\delta(D)=2|D|-|N(D)|.
$$

We have $\delta(C)\le1$ and $\delta(\varnothing)=0$. Suppose a nonempty proper subfamily has positive deficit. Choose a **proper** $D$ maximizing the deficit among all subfamilies. This is possible because deficits are integers and the full family has deficit at most one.

Irredundancy gives a vertex missed by $D$. Freeze the variables in $N(D)$ at this vertex. The remaining equations cover a strictly smaller cube. For every nonempty subfamily $J$ of the remaining rows, the number of variables it still uses is

$$
|N(D\cup J)|-|N(D)|=2|J|+\delta(D)-\delta(D\cup J)\ge2|J|.
$$

In particular no remaining row became constant. We have a failed count test in smaller dimension, contradicting the first direction. This proves $\delta(D)\le0$ for every proper subfamily.

Finally, if $\delta(C)\le0$ too, freeze any one coordinate at zero. Every row subset loses at most one variable, so all nonempty subsets still satisfy the count test. The smaller cube is covered, again impossible. Hence $\delta(C)=1$ and only the full family is tight. This proves the claimed equivalence for every dimension limit $N$.

## Does the boundary admit spurious covers?

The [example in finding 76](../../proof-scope/FullRows.md#5-checks-and-the-one-small-wording-discrepancy) adds the equation with sum zero to $y_1=0,1$. In dimension one that repeats $y_1=0$. The [example's nonessentiality lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Examples.lean#L18-L43) starts in dimension two. The actual upper bound in dimension one pairs the leftover variable with zero and adds the equation with sum **one**, giving exactly the two required points.

The [affine version](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L94-L106) explicitly excludes the empty subspace. The [numbered matrix version](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L26-L30) omits a separate nonzero-row test. A zero row that holds at its own vertex would hold everywhere and preclude a private vertex for any other row. For $n\ge1$ some nonzero row must occur because every variable is used. Thus a zero row is impossible. The [conversion proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Arrangements.lean#L107-L143) uses exactly this restriction. At $n=0$ a single equation $0=0$ would pass the matrix test, whereas no proper hyperplane exists.

## Independent controls

To test the reduction where the bound actually fails, we used the [positive-characteristic cases](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L86-L95) excluded from the real theorem. [The checker](boundary.py) normalizes the first nonzero coefficient to one and enumerates every set of up to $\lceil n/2\rceil$ proper hyperplanes for the indicated fields and dimensions. This covers every possible minimal violation of either assertion. Repeated planes cannot occur in a minimal cover.

| Field | Dimensions checked | First failure | Small essential covers there | Minimal failures of the count test there |
| --- | --- | --- | ---: | ---: |
| Two elements | 1–3 | 3 | 1 | 1 |
| Three elements | 1–5 | 5 | 136 | 136 |

The two collections agreed as sets. In dimension five, 16 of the 136 families were parallel and 120 were not. Every example had the full family as its only nonempty tight set. Run `python3 -B boundary.py` and compare [boundary.log](boundary.log) for all 7,980,495 families. These are controls outside the characteristic-zero hypothesis. The general equivalence is a written proof. We did not rebuild either Lean project.
