# Note 152 · Two differences in the elementary formula construction

**Both bounds in Appendix B survive.** We checked [Theorem B.1][b1], [Remark B.7][strong] and [Proposition B.8][b8] against their [formal statements][statements]. This review is confined to the elementary Boolean formula example.

* The [edge and trial thresholds](#the-threshold-in-lemma-b6) in Lean are strict. Substituting the paper's trial convention into the formal graph interface can give a wrong answer. This happens at unbounded lengths. The specific graph construction has a stronger property that rules it out.
* The [explicit family](Layout.md) used to prove Proposition B.8 ignores at least eight ninths of its inputs. The paper's recipe uses all of them. This changes which inputs are accepted, even allowing arbitrary renumbering. Both families meet the existential claim.

## The threshold in Lemma B.6

The [paper][threshold] requires an edge between any two coordinate sets of size **at least** $\delta k$. A successful one-sided trial family must have at least that many successful coordinates. At $\delta=1/q$, Lean's [Often and OneSided][often] require **more than** $k/q$. Its [Design][design] only promises edges between two such strictly large sets. This changes both a hypothesis and a guarantee.

Take $q=k=3$, with the even-parity code and the identity permutation as the graph. All three coordinates are checked for even parity in each window. There are four words. The minimum distance is two and any two sets of size at least two intersect. These data satisfy the formal design.

Now make every table row 000 and the comparison word 011. Select one row with a trial that succeeds only at the first coordinate. This can be implemented by the identity selector on a bit, with trials returning that bit, zero and zero. It meets the paper's success threshold exactly. The true comparison succeeds, but the mismatch set is the last two coordinates. No identity edge connects these to the first coordinate. The [shared expression][share] returns zero.

This is a counterexample to **combining** the paper's trials with only the formal graph guarantee. It is excluded by both complete specifications. The paper excludes the graph, and Lean excludes the trial. Testing every codeword, table and triple of success sets here gives 5,652 misses out of 131,072 choices under the mixed conditions, and zero out of 32,000 under Lean's conditions.

## The same failure at arbitrarily large lengths

Fix the constant $q_0$ from the [concrete code construction][construction], put $q=2q_0+3$, and take $k=qa$ for any positive integer $a$. We construct a valid abstract design with a mismatch set $L_0$ of size $a+1$ and an untouched trial set $R_0$ of size $a$ on the opposite side.

**Code.** Use three disjoint blocks. The first repeats one bit $a+1$ times on $L_0$. The second uses the [Tanner code][tanner] with $2a$ vertices per side, obtained by using parameter $6q_0a$. It has $2q_0a$ coordinates, dimension at least $2a$ and distance greater than $2a$. The remaining $2a-1$ bits must be zero. This gives dimension at least $a$ and distance $a+1$. One common even-parity predicate on $q$ positions suffices for [all the windows][windows]. Use $q$ copies of a bit to force it to zero since $q$ is odd. Pad shorter parity checks, including pairwise equalities, with those forced zeros. There are at most $q_0a$ core checks, $a$ equalities and $2a-1$ zero checks. Repeat checks to fill the $2k$ windows.

**Graph.** Choose a [constant-degree permutation family][existence] on $k$ points with expansion parameter $\eta=1/(4q)$. Start with its edges except those in $L_0\times R_0$. Write $L_1,R_1$ for the complements.

Add edges from $L_1$ by taking the original neighbors and projecting the right side onto $R_0$ with fibers of size at most $q$. Do the reverse construction from $R_1$ into $L_0$, orienting the resulting edges from left to right. Each projection exists by the target sizes. The left degree stays bounded by a constant since each original map is a permutation and projection fibers have bounded size. If a left vertex has no edge, give it an edge to $R_1$. Repeat edges to equalize the degrees. The excluded rectangle is still empty.

Any subset of size $u\le\eta k$ has at least $qu$ original neighbors. For $u>0$ this follows from the [Tanner inequality][neighbors], since $\eta^2+(1-\eta^2)u/k<1/q$. Therefore each added construction reaches at least $u$ projected neighbors from such a subset.

Suppose sets $P,Q$ of size greater than $a$ have no joining edge. Write $t=|P\cap L_1|$, $s=|Q\cap R_1|$. Each is smaller than $\eta k$, since otherwise [ordinary mixing][mixing] already gives a retained edge from that outside part to the opposite set. The projections force

$$
|P\cap L_0|+s\le a+1,\qquad |Q\cap R_0|+t\le a.
$$

Adding gives $|P|+|Q|\le 2a+1$, impossible. Thus the formal strict graph condition holds. Use the zero table, the word supported on $L_0$, and the selector bit repeated on exactly $R_0$. This gives the same missed comparison for every $a$ at fixed $q$ and bounded degree.

## Why the actual construction works at equality

In the [actual proof][construction] the neighbor maps come from a family of permutations with [mean-zero norm bound][norm] $\varepsilon=1/q$. This is more information than the abstract edge predicate retains. Let $P,Q$ now have densities $x,y\ge\varepsilon$ on a nonempty coordinate set. If they have no edge, center both indicators by subtracting their means. The normalized inner product of the first with the neighbor average of the second is $-xy$. Cauchy–Schwarz gives

$$
xy\le\varepsilon\sqrt{x(1-x)y(1-y)},\qquad
xy\le\varepsilon^2(1-x)(1-y)<\varepsilon^2.
$$

That contradicts $xy\ge\varepsilon^2$, even at equality. This argument recovers the closed threshold for the constructed graph. Even ordinary mixing suffices if only the selector is at equality and the mismatch set is strictly larger. The selector in the counterexample cannot arise in the actual self-composition. The [formal sharing proof][formalshare] already uses strict inequalities on both sides, and the [actual trials][trial] obtain strict distance from the code. On inputs with inconsistent bit pairs, a pair with both bits on makes every guarded trial succeed. Otherwise a missing bit or invalid word makes every trial fail, exactly as in the [paper's monotone extension][positive].

The [depth calculation][depth] places the trials at most $2\log k+O(1)$ below the root and the compared bits only $\log k+O(1)$ below it. The [substitution][monotone] therefore costs $3\log k+O(1)$. For [strong composition][protocol], replacing zero-valued rows on Alice's side by zeros and one-valued rows on Bob's by ones preserves the values by monotonicity. The reported entry has Alice's bit one and Bob's zero, so neither row was replaced. Their original row values must differ. Neither the monotone bound nor the stronger communication conclusion loses a logarithmic factor.

## Independent checks

Run `python3 -B check.py` for [the finite enumerations](check.log) and `lean -j1 -DautoImplicit=false Boundary.lean` with Lean 4.34.1 for [the axiom reports](boundary.log). [The checker](check.py) also covers the [layout comparison](Layout.md). [The standalone Lean proof](Boundary.lean) checks the small code distance, strict intersection, missed comparison, final counting contradiction, scaled density inequality and abstract injection for the layout bound. The graph construction, centering argument and transfer to the upstream results are written proofs. We did not rebuild the upstream project.

[b1]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L5-L9
[strong]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L84-L86
[b8]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L92-L105
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Statements.lean#L86-L99
[threshold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L21-L35
[often]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Design.lean#L19-L34
[design]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Design.lean#L54-L66
[share]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L59-L66
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L101-L129
[tanner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L25-L73
[windows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Design.lean#L47-L52
[existence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Expanders.lean#L88-L94
[neighbors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Families.lean#L135-L142
[mixing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Families.lean#L103-L119
[norm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs/Families.lean#L14-L17
[formalshare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Function.lean#L71-L85
[trial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Function.lean#L54-L69
[positive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L72-L81
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Function.lean#L134-L141
[monotone]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Monotone.lean#L61-L73
[protocol]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Strong.lean#L13-L29
