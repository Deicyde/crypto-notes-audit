# Note 218 · Can a redundant equation disguise a missing variable?

**Theorem 1.1 passes an incidence-only test.** For $n\ge1$, consider any finite set of affine equations on the Boolean cube, even allowing constant equations. Require coverage, and require that **in each coordinate direction some cube edge has no single equation containing both endpoints**. The least size passing this test is exactly the least size in [Theorem 1.1][paper]. Over the reals, at or below $\lceil n/2\rceil+1$ rows, the test and the paper’s essential-cover condition agree on every individual family.

**The positive dimension guard matters.** For $n=0$, the constant equation $0=0$ covers the unique vertex and the edge test is vacuous. No equation has a nonzero coefficient, so there is no essential cover. Both the [paper][paper] and [Lean][spec] start at one.

## The quantifiers

The [formal definition][def] requires a nonzero normal for each row, coverage, absence of a covering proper subset and a nonzero coefficient somewhere in each column. A column can occur solely in a redundant row. To test which columns are genuinely necessary, fix any set of coordinates $I$. The following are equivalent.

1. For every fixing of the other coordinates, there is a single row covering that entire face. Different faces may use different rows.
2. One covering subfamily ignores **all** of $I$ simultaneously.

In the first condition, subtract the equations at the endpoints of an edge of the face. The row’s coefficient in that direction is zero. Keep all rows vanishing in every column in $I$. Those rows cover every face. Conversely each of those rows, if true at one point of a face, holds on the whole face.

For $I=\{i\}$, negating the equivalence says that the edge test in direction $i$ holds exactly when **every covering subfamily** uses $i$. Hence an essential cover passes the test. In the other direction, take an inclusion-minimal covering subfamily. It uses all variables. A false constant cannot occur in it, and a true constant would defeat the edge test in every direction. Its rows therefore define proper hyperplanes. This proves equality of the two least-size statements over any field, without the numerical lower bound.

If the family already has at most the proved minimum size, the subfamily must be the whole family. One more row can break this equivalence. Over the reals in two dimensions, $x=y$ and $x+y=1$ form an essential cover. Adding $x+y=0$ preserves the test, since all three rows involve both coordinates, but introduces redundancy.

This also distinguishes the [separate condition of Sauermann and Xu][other]. The four rows $x=0,x=1,y=0,y=1$ meet their pointwise condition, yet no direction passes the edge test. Conversely, in the [three-dimensional pairing cover][paper], only $z=0$ holds at $(0,1,0)$, so there is no row there involving $x$. The essential cover still passes the edge test.

## A sharp consequence one row below the minimum

Suppose $m\le\lceil n/2\rceil$ real hyperplanes cover the cube and every variable occurs. There is a single covering subfamily ignoring at least

$$n-2m+4$$

coordinates. At $m=\lceil n/2\rceil$, this gives **four** in even dimension and **three** in odd dimension. For $n=1,2,3,4$ the hypotheses cannot hold. No proper hyperplane contains all vertices, so a two-row cover by proper hyperplanes is automatically irredundant. The main bound then excludes the stated combination of size and variable use.

To prove the count, take an inclusion-minimal covering subfamily of size $s$. By the [crowdedness bound][crowd] it uses at most $2s-2$ variables. If $s=m$, that is less than $n$, a contradiction. Hence $s\le m-1$, giving the claim. By the face equivalence, these omitted directions can be witnessed from incidences alone.

**Sharpness for every $m\ge3$ and $n\ge2m-1$.** Use the paper’s [pairing cover][pair] on the first $2m-4$ bits. Append one redundant equation saying that the sum of the remaining $n-2m+4$ bits is zero. Every original row keeps a private vertex by taking a private witness of the pairing cover and setting exactly one extra bit to one. Thus every covering subfamily retains every original row. The extra coordinates can all be ignored together and no others can be dropped.

Individual omissions need not be simultaneous. With nine coordinates take the four rows $x=0,x=1,y=0,y=1$ and the equation that the other seven bits sum to zero. Every coordinate can be omitted by a suitable subcover. No subcover can omit all nine.

## Verification

[assemble.sh](assemble.sh) takes the exact [cover][def] and [variable-count][variables] definitions from the pinned CC0 source. [Faces.lean](Faces.lean) proves the face and edge equivalences, extraction of an essential subfamily, the dimension-zero boundary and the equivalence of the two `IsLeast` statements. The pointwise comparison `threshold` takes a lower bound as an explicit premise. The simultaneous omission theorem `one_short` takes [the upstream irredundant-cover bound][crowd] as its only external mathematical premise beyond the input conditions. [The original proof][main] supplies those bounds in characteristic zero. This replay does not rebuild the companion permanent argument or imply the same numerical minimum in positive characteristic.

The sharpness construction and examples above are written arguments. [check.py](check.py) independently enumerates real equation traces in dimensions zero through three, then all multisets of such traces through the proposed minimum, including repeats and both constants. For a candidate trace, append a one to each of its points and compute integer elimination ranks. Every outside point must increase the rank. Conversely, if all do, an affine functional vanishing on the trace can avoid all outside points, since a real vector space cannot be covered by finitely many proper subspaces. For nonempty traces, flipping a coordinate changes membership somewhere exactly when its coefficient is nonzero. Empty traces never contribute to a cover or help cover a face. The script checks every free-coordinate set for each cover and tests the sharp constructions in dimensions five through ten. See the [finite log](expected-python.log).

Use Lean 4.34.1 with the [pinned Mathlib dependencies][manifest] built. Run from this directory.

```sh
src=/absolute/path/to/crypto-notes
export LEAN_PATH="$(cd "$src/notes/000017-index-of-encryption-and-complexity-notes" && lake env printenv LEAN_PATH)"
sh replay.sh "$src"
```

The [runner](replay.sh) treats warnings as errors, rejects placeholders and compares all 13 axiom reports to [expected.log](expected.log). The [second run](verified.log) matched.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L7-L20
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L18-L34
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L18-L45
[variables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Definitions.lean#L67-L75
[other]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Statements.lean#L48-L52
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/UpperBound.lean#L81-L108
[crowd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L17-L35
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Main.lean#L19-L44
[manifest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lake-manifest.json#L4-L13
