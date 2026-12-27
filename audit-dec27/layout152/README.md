# Note 152 · Reversing the conditional count in Proposition B.8

**One layout keeps almost every input the full function accepts. Another keeps none.** [Finding 102](../../v1-audit/152/Layout.md) bounded how often the full function accepts among inputs accepted by the smaller one. That fraction is exponentially small for *every* layout. We asked what happens when the denominator is reversed.

Both tests below use the same code on the active positions. This isolates the layout choice in [the formal witness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L171-L212). The result concerns the zero extension described in [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L21-L29). It makes no claim about a separately chosen unrelated code.

## Two placements of the same smaller function

Let C be a binary code of length m containing zero, with c ≥ 2 words and minimum distance d ≥ 2. Extend its words by k−m zeroes, where k ≥ 2m. On the same three k × k matrices take

* A to be the acceptance set of [the full recipe](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/tex/elementary.tex#L90-L104) with the extended code.
* B to be the acceptance set of [the smaller test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L21-L46) on the upper-left m × m squares with C.

Both tests check all table rows and the word formed by the row ORs of the third matrix. They require a selected row that differs from that word. A nonzero row of the second matrix selects it.

For this aligned placement,

$$\frac{d}{8\cdot 2^m}\ \le\ \frac{|A\setminus B|}{|A|}\ \le\ \frac{m+2}{2^m}.$$

The [source dimensions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L77-L85) have k/6 ≤ m ≤ k/3 for large k. The [Tanner code](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/ExpanderCodes.lean#L24-L73) has linear distance. Thus the fraction missed is of order $m2^{-m}$.

For the second placement swap the first m selector rows with rows m through 2m−1 of the word matrix, counting from zero. Apply the smaller test there. Every member of A now has an all-zero smaller selector, so **the intersection is empty**. This permutation is its own inverse. Both placements can be obtained by permuting the ambient positions of any injection in the formal construction, since a bijection of two equally sized subsets extends to the ambient finite set. We are comparing coordinate choices at each length. We do not assume the formal embedding has a particular order.

## Counting on the aligned placement

Use the uniform distribution on inputs. Write $u=2^m$, $v=2^{k-m}$. Fix the full word y with t ones. Each of its nonzero rows has $uv-1$ possible bit strings. The chance of losing that one when reading just the first m columns is

$$p=\frac{v-1}{uv-1},\qquad \frac1{2u}\le p\le\frac1u.$$

Once y is fixed, full acceptance constrains the table and selectors independently of how the word rows realize y. The loss events across the t rows are independent.

For each table row and its selector there are $D=cuv$ choices after checking code membership. Of these, $b=(u+c-1)v$ fail to supply a witness against y in the selector prefix. Indeed, the table row may equal y, or it may differ and all prefix selectors be zero. Thus the chance of no early witness in the first m rows is $(b/D)^m$. Conditioning on full acceptance only reduces this probability, since every early witness is a full witness. If no word bit is lost and there is an early witness, both tests accept.

The chance of a word loss is at most $m/u$. The other failure probability is at most $2/u$, because $b/D\le (1+1/u)/2$ and $(1+1/u)^m\le 2$ when $2m\le u$. This proves the upper bound.

For the lower bound, the number of accepting table and selector settings is the same for every valid y. It is $D^k-(uv+c-1)^k$. Thus among accepted inputs each y has weight proportional to $(uv-1)^t$. At least half the mass is on nonzero words, each with t ≥ d. Losing exactly one bit makes the prefix word invalid by distance. This happens with probability $t p (1-p)^{t-1}\ge t/(4u)$ because $m/u\le1/2$.

### The leading term

For c ≥ 4, k ≥ 3m and m ≥ 6, let w be the largest number of ones in a codeword. Then

$$\frac{w}{u}-\frac{w(w+1)}{u^2}\ \le\ \frac{|A\setminus B|}{|A|}\ \le\ \frac wu+\frac{2}{u^2}.$$

In fact $b/D\le 1/4+1/u$, so the no-witness term is at most $2/u^2$ using $8m\le u$. The total share of words below maximum weight is at most $(c-1)/(uv-1)\le1/v$. For maximum weight, use the same one-loss event, now with $p\ge(1-1/v)/u$ and $(1-p)^{w-1}\ge1-(w-1)/u$. The lower estimate follows by multiplying these three bounds and using $v\ge u$. The source’s [positive rate and distance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Design.lean#L54-L61) ensure these cases apply for all sufficiently large lengths.

## Theorem impact and reproduction

[Proposition B.8](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Statements.lean#L95-L99) asks for a polynomial-time family with a formula-size lower bound and a self-composition depth upper bound. It imposes no condition on the overlap with another family. [The proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000152-tight-krw-conjecture-false/lean/KRW/Elementary/Explicit.lean#L191-L212) uses injectivity to transfer the lower bound and uses the same placement in both copies of the depth construction. Neither estimate assumes agreement with the full recipe. This is a qualification of the witness comparison in finding 102.

Run `sh replay.sh` here with Lean 4.34.1 and Python 3.10 or later. [Aligned.lean](Aligned.lean) checks the deterministic sufficient event, the swap and disjointness, and the finite arithmetic bounds, including `aligned`, `one_lost` and `sharp_misses`. It represents bits by propositions and models the code by its membership test. The row counts, conditioning argument, distance implication and sum over codewords are written arguments. It uses Std and does not import the upstream proof.

The [counter](count.py) checks the bounds with exact integers on 22 examples. On five of them it independently enumerates all possible individual rows and combines their multiplicities. Its normalized miss is $2^m |A\setminus B|/(m |A|)$. Only the displayed decimals are rounded. These small codes illustrate the count independently of the source’s large fixed parameters. The [runner](replay.sh) compares [16 axiom reports](Aligned.log) and the [finite results](count.log).
