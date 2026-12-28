# Note 152 · One full-length family meeting both thresholds

**The two changes in [101](README.md) and [102](Layout.md) can be made together, with the original density $1/q$.** For every sufficiently large $k$, one function on all $3k^2$ bits meets the paper’s closed cutoff, Lean’s strict distance requirement and both bounds in [Proposition B.8][prop]. Its composition uses every bit too. The graph and the formulas can even be printed in polynomial time.

The delicate point is that Lean uses [one common test][design] on every window of $q$ positions. With legal choices of the source matrix, **no rewiring of those windows can implement the paper’s zero extension** while retaining that test. The construction below changes the test when extra positions are needed.

## A failed shortcut at the actual parameters

The [source][source] fixes $q=128s$ with $s\ge2048$. Its matrix $H$ has $32s$ rows and $q$ columns. It needs to double the weight of every vector of weight at most $s$. An input window passes if $Hx=0$.

This requirement permits $H\mathbf 1=0$. To prove it, take the rows independently and uniformly from the even-weight vectors. For any fixed nonzero $x$ of weight at most $s$, simultaneously flip one row entry inside its support and one outside. This pairs even rows giving opposite dot products with $x$. Thus $Hx$ is uniform on $32s$ bits. The [source’s volume bound][volume] gives at most $2^{9s}$ possible light inputs and at most $2^{12s}$ outputs of weight at most $2s$. The probability that even one nonzero light input has such an output is at most

$$
2^{9s}2^{12s}/2^{32s}=2^{-11s}<1.
$$

Fix a successful matrix. Every window on the all-one word passes, even with repeated positions. A single required zero rules that word out. This disproves the proposed shortcut for an admissible choice of $H$. The source makes no promise about which matrix is chosen and its smaller witness never needs this extension.

## The same density at every length

Write $k=qa+b$ with $0\le b<q$ and $a\ge1$. Use [the source’s Tanner construction][tanner] at parameter **$3k$**. Its [coordinate type][coord] now has $m=qa$ positions. Append $b$ positions required to be zero.

* **Rate and distance.** There are $2a\cdot32s=m/2$ scalar parity equations before extension. The new total is $m/2+b\le k$, so dimension is at least $m/2\ge a+1>k/q$. The [strict distance proof][distance] gives more than $a$ differences in the core, hence at least $a+1>k/q$ differences at full length. Using integrality here avoids reducing the density.
* **Common window test.** If $b=0$, keep the original test. Otherwise pick one nonempty proper row of $H$. Such a row exists since a matrix with only empty and full rows would send a weight-two vector to zero. Add this row over $\mathbb F_2$ to every full row, retaining the chosen row. The equations are equivalent and each now reads at most $q-1$ bits.
* **Force the extra zeroes.** Use even parity on the first $q-1$ slots, ignoring slot $q$. Test each added bit by repeating it in every slot. Since $q-1$ is odd this forces zero. Supply each shortened equation’s positions and fill all unused slots with the first extra bit. Once the zero tests pass, the remaining tests are exactly the required equations. Repeat tests to fill Lean’s $2k$ windows. The predicate is common within each length. The two cases depend only on $k\bmod q$.
* **Closed edge threshold.** Use the [polynomial-time permutation family][graph] on $k$ positions with parameter $1/(2q)$. For both sets of size at least $k/q$, the product of their sizes exceeds $(k/(2q))^2$. This is precisely the [strict mixing test][edge]. It works even when a trial succeeds only on added coordinates. The earlier [cycle argument](../../audit-dec27/cutoff152/README.md) gives an alternative when only a strict graph is available.

## Checking the same function against both bounds

Use a bijective layout of the three full matrices in [the function definition][function]. Put a nonzero word in every table row, set the word inputs to zero and select exactly one row using a single bit. The answer is one. Any table or word bit flip makes a word invalid by distance. Flipping the sole selector removes the witness. Its position was arbitrary. For composition use the two inputs witnessing sensitivity in one chosen inner row and realize the other outer bits on separate rows.

The [table counting lemma][count] takes a length budget $n$. **Use $n=2k$**, since the table function has $2k$ arguments. Reusing the [original call][old] at $n=k$ would violate its input bound after enlarging the matrices. Both hypotheses now hold, $2k\le6k$ and $2k\le 2k$. Fix the resulting table and use the [column restrictions][columns]. Summing the disjoint literal counts yields at least $kc(2k)^2/\log_2(2k)$ leaves. The evaluation algorithm takes the table as input and never searches for the hard table.

The [composition lemma][depth] accepts an arbitrary design. With $\ell=\lceil\log_2 k\rceil$ its bound is $5\ell+2\,\mathrm{overhead}(q,r)+2$, where the degree $r$ is constant. To print the formula, enumerate the parity tests, the edges and the [shared comparison][comparison]. Use balanced binary trees for the row and edge operations. Each local predicate has constant arity. The [window generator][source] and permutation family take polynomial time. Even with all copies printed separately, a binary tree of this depth has $O(k^5)$ nodes. Labels have logarithmic length. Evaluating the uncomposed function needs only the matrix tests, row ORs and comparisons. Finitely many smaller lengths may return zero.

Thus both the original [existential formal statement][formal] and the recipe using every input retain the explicit separation. This analysis concerns the elementary appendix alone.

## Reproduction and limits

Run from this directory and compare the [Lean reports](Full.log) and [finite results](cases.log).

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Full.lean
python3 -I -B cases.py
~~~

[Full.lean](Full.lean) checks the numerical implications, common predicate obstruction, parity identities, window lengths and preservation of sensitivity under composition. [The finite check](cases.py) uses two eight-bit blocks at $k=16,\ldots,23$. It checks the window conversion, every bit’s sensitivity and 2,133,330 pairs of nonzero differences and minimal trial sets. A control graph misses a valid difference at exactly two successes. These small matrices illustrate the logic. The general existence, rank, formula and time arguments above are written proofs. Both earlier replay scripts and the original finite check also matched. No upstream build was performed.

[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L90-L104
[design]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Design.lean#L47-L61
[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L101-L127
[volume]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/LinearSize/InnerCode.lean#L12-L34
[tanner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L24-L57
[coord]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L77-L85
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L59-L73
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/LinearSize/Expanders.lean#L64-L88
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Families.lean#L111-L121
[function]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L21-L46
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/HardTable.lean#L12-L17
[old]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L191-L210
[columns]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L108-L152
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L70-L92
[comparison]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L59-L68
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Statements.lean#L95-L99
