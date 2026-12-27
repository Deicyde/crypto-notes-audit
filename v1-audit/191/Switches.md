# Note 191 · Can all four primes fail on the same product?

**Three really can fail at once.** For any choice of three indices, a word with exactly three switches can make each selected prime fail the required mapping property on a different maximal path. The fourth works on every path. This verifies that the margin of one index in the [reverse implication][reverse] can be exact. It gives no false zero in [Theorem 1.1][main] and does not establish a minimum prime count for other proofs.

In the [rank-one reduction][gap], a product between two copies of $R=vu^\top$ succeeds when $u^\top Wv=0$. Prefacing the edges of $W$ by the loading edge and appending the final edge turns this into a test for fixing zero. A positive answer forces three switches. The proof must then reject arbitrary jumps between paths, even when all three switches are of the same kind. The proof seeks one **common** prime at which the first path sends zero to a nonunit and every later path sends every unit to a nonzero nonunit. The [intervening wrappers][wrapper] send nonunits to units. Here “unit” means a rational number of valuation zero.

## A path violating both requirements

Use a noninitial state with instruction “increment counter one and halt.” One may add this state with no incoming transitions to the undecidable machine, leaving its halting set unchanged. Its matrices still belong to the alphabet. Fix any nonhalting input of this enlarged machine. Choose any [admissible primes][params] $p_i$ and fix an index $j$. For the [steps and marks][edges] below, heights are $h_i(x,y)=x+iy$.

* Take $a$ steps $(7,-1)$, entering the rule on the final step. This marks $A=(7a,-a)$ with 16.
* Take $jt$ steps $(-1,2)$, exiting on the last one. Switch up one and step down once, erasing the exit mark.
* Walk down $(2j-1)t$ more steps, marking only the last with $-16$. The last step marks $B=A+(-jt,t)$. Take $r$ further unmarked steps down to $Z$.

The only surviving marks tie exactly at $j$. Put $p=p_j$ and $D=\prod_{i\ne j}p_i^{8(j-i)}$. In the [path formula][path], the sum is $b=16\mu(-A)(1-D^t)$. Set $e=\nu_p(D^{p-1}-1)$. This is positive by Fermat and finite by unique factorization. Choose $r\ge1$ with $8jr-5\ge e$ and take

$$
t=(p-1)p^{8jr-5-e},\qquad a(7-j)>jr.
$$

Raising a rational number congruent to one modulo an odd prime to the $p$-th power increases the valuation of its difference from one by exactly one, by the binomial expansion. Hence $\nu_p(1-D^t)=8jr-5$. The path runs from phase zero to phase one. Its affine constant has valuation $5+8(h_j(Z)-h_j(A))+8jr-5=0$. The multiplier has valuation $1+8h_j(Z)>0$. Thus zero **and every unit** map to units. At each other prime the two terms in $b$ have different valuations, both multiples of eight. The [good-index condition][good] holds there.

## Combining blocks and testing the actual product

Concatenate the three selected paths between the loading and final edges. Each path ends at Down and the next starts at the increment state. The loading edge ends at a different state and the final edge starts at Left. Thus the five maximal paths are exactly the two singleton edges and the three constructed blocks. The singletons have one nonzero mark each, so all four indices are good for them. Precisely one index remains for [the whole argument][jump]. It excludes a zero because the first jump gives a unit and the last path must send a unit to a nonzero point.

The [independent replay](switches.py) uses a two-state machine. State zero loops on a zero first counter and otherwise decrements it and enters state one, which increments and halts. Input zero never halts. We use $m=50$, enough for all 42 vertices including unused rules, and primes $809,811,821,823$. Here $r=1,a=2$ and $e=1$ work throughout. The two-state example only tests the reduction on a particular machine. The four exact cancellation valuations are $3,11,19,27$.

The script also constructs the rational edge matrices and [singular input][input], [clears denominators][clear] and multiplies the resulting integer matrices modulo 1009 by repeated squaring. The [four nonzero residues](switches.log) independently rule out zero for those products. This is a written argument with exact arithmetic checks, without a new Lean build.

~~~sh
python3 -B switches.py | diff -u switches.log -
~~~

[reverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L199-L223
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo.lean#L54-L75
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Reduction.lean#L54-L72
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L18-L28
[edges]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Graph.lean#L99-L127
[path]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L99-L126
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Ties.lean#L193-L210
[jump]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L95-L122
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L183-L202
[wrapper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L51-L55
[clear]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Denominators.lean#L15-L24
