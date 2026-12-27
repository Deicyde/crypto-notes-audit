# Note 152 · Which of the 3k² inputs does the explicit example use?

**Proposition B.8 is existential.** [The paper][paper] gives one family with three full $k\times k$ input matrices. [The formal result][formal] has the right input length and bounds, but [its witness][witness] uses smaller matrices inside that length. The two recipes give different functions under **every** permutation of the input bits for sufficiently large $k$. We give a direct transfer back to three full matrices below.

## Every bit versus at most one in nine

In the paper the first matrix $T$ is the table. The second gives a selector bit $a_i$ by OR of each row, and the third gives a word $y$ by the same rule. All rows of $T$ and the word $y$ must belong to the code. At least one selected row must differ from $y$. [Lean's formula][function] agrees at the same internal dimension.

For a linear code of positive dimension and minimum distance $d\ge2$, take all rows of $T$ equal to a nonzero codeword, all word inputs zero and precisely one selector input one. The output is one. Changing any table bit makes a row invalid. Changing any word input makes $y$ invalid. Changing the single selector removes all selected rows. We can choose its position arbitrarily. Every one of the $3k^2$ bits is essential.

Lean sets the [internal dimension][coordinate] to

$$
m=q\lfloor k/(3q)\rfloor,\qquad k/6\le m\le k/3\quad(k\ge6q).
$$

It [embeds][embedding] just $3m^2$ positions into $3k^2$. At most one ninth can affect the answer, regardless of the layout. Both the outer and the inner application use the same restriction. Thus the composed function depends on at most one in 81 of the input bits. Composition of the full function with itself uses every bit. For any chosen bit, realize an inner pair that changes that row's value and fill the other rows to put the outer function at a sensitive input. Both output values can be realized independently in each row.

## Comparing the accepted inputs

Call the full acceptance set $A$ and the padded one $B$. Even after arbitrary renumbering, at least $k^2-3m^2\ge2k^2/3$ positions **in the full table alone** are ignored by the padded function. If $f_i$ of them fall in row $i$, choose $\min(f_i,d-1)$ of those positions. Their total $b$ obeys

$$
b\ge\frac{d-1}{k}\sum_i f_i\ge\frac{2k(d-1)}3.
$$

Flipping any subset of these $b$ bits preserves membership in $B$. In each group of $2^b$ possible settings there is at most one member of $A$, since two distinct settings differ in some table row in at most $d-1$ places. Hence

$$
|A\cap B|\le 2^{-b}|B|.
$$

With the [paper's linear distance][code], at most a $2^{-\Omega(k^2)}$ fraction of the padded family's accepted inputs are accepted by the full family. This is a conditional count. It gives no comparable bound with $|A|$ in the denominator or on agreement over all inputs.

## Recovering the paper's full example

Use the concrete [Tanner code on the first $m$ positions][tanner] and require the other $k-m$ word positions to be zero, as suggested in [the paper][code]. This extends the **codewords**, leaving all input variables in use. The [construction][construction] has $q=128s$ and $32s$ checks at each endpoint per vertex, hence $m/2$ checks in total before extension. Adding $k-m$ single-bit checks stays within $k$. The fixed local matrix and polynomial-time inverse permutations generate the equations. The dimension and distance are at least $m/q\ge k/(6q)$. A [permutation graph][graph] with norm parameter $1/(12q)$ on the full $k$ coordinates hits all pairs of sets of density at least $1/(6q)$ by [mixing][mixing]. The graph is needed for the depth bound alone.

* **Polynomial time.** Check each table row and the OR word, then compare selected rows. All tests use the polynomial-time check generator just described.
* **Size.** Set all entries outside the three upper-left $m\times m$ squares to zero. The extra table rows are valid and unselected. The remaining function is precisely the smaller example. Any full formula restricts to it without increasing the number of literal leaves. Renaming those leaves using the embedding gives a formula for the padded function. Thus its [proved lower bound][witness] transfers. In the underlying [restriction argument][restriction], each column keeps different literal occurrences. The restricted formulas can share internal gates of the original tree. The proof only sums the leaf counts.
* **Depth.** Here the restriction argument would go in the wrong direction. Use one trial per coordinate, comparing a selected row at that coordinate while checking all rows and the OR word. Balanced binary operations put one trial at depth $2\log k+O(1)$ and the whole function at $3\log k+O(1)$. Each true comparison succeeds on a linear fraction of the coordinates. For an outer selector that is an OR of $k$ inner outputs, taking the OR of their trials at the same coordinate preserves this guarantee. In the [shared expression][share], the inner table values and selector trials cost $3\log k+O(1)$ and sit under at most $2\log k+O(1)$ additional levels. The OR word costs $4\log k+O(1)$ and sits under just $\log k+O(1)$ levels. Checking all outer table rows adds at most $2\log k+O(1)$ to the depth of their entries. Thus the full composition has depth $5\log k+O(1)$, matching the [formal depth calculation][depth].

## Independent check

For a small example take $m=2,k=6$ and the two-word repetition code, extended with four zeros. [The checker](check.py) tests a sensitive assignment for each of the 108 full inputs, verifies the restriction on all 4,096 assignments of the twelve inner bits, and counts joint acceptances by grouping each row according to its full and two-bit ORs. It independently counts the two families' acceptances and checks the mask inequality through dimension 80. See [the exact counts](check.log) and [the standalone injection](Boundary.lean). This is a finite example, separate from the large fixed parameters of the upstream expander. The general transfer is a written argument.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L90-L104
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Statements.lean#L95-L99
[witness]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L191-L212
[function]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L21-L46
[coordinate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L77-L85
[embedding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L171-L183
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L21-L29
[tanner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L25-L73
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L101-L129
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Expanders.lean#L88-L94
[mixing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Families.lean#L103-L119
[restriction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L108-L152
[share]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L59-L68
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L70-L92
