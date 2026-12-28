# Note 155 · When must the query edges have a common order?

**Theorem 1.1 passes.** The [paper][models] and [formal statement][main] both require acyclicity of the whole network. Requiring acyclicity only after fixing an input breaks a specific step of the proof, even for the [same duplicate predicate][dup] and networks with exactly one path on every yes input. We can locate the difference more precisely.

Put $m=2^b$, $D=2b$, $b\ge1$. Fix a word position in advance and [charge all $h$ edges][reads] testing that word $Y$, used or unused. The program is a single graph that must work on **every** input. Call a fixed assignment to the other words a row.

| Requirement | Minimum charge for one designated word |
|---|---|
| The full graph is acyclic | $\Theta(b\sqrt m)$ by the [original bound][charge] and [previous construction][prior] |
| Each row allows a common order of the designated contacts on consistent source-to-sink paths across all completions | $\Theta(b\sqrt m)$ |
| Each full input leaves an acyclic graph | $\Theta(\sqrt{bm})$ |

In the middle row we also require acyclicity on each full input. A sufficient condition is that fixing just the other words, leaving all edges of $Y$ in place, already gives an acyclic graph. The order may vary from row to row. In the parity case the condition includes paths on inputs with positive even path count.

These estimates hold for [reachability and odd path count][paths], even if the upper bound must use an unambiguous network. The middle condition for every word still gives the [headline total lower bound][exact] on [summing][final]. **The last line is a separation for the local lemma only.** Its upper bound can spend exponentially many edges reading the other words. It gives no cheaper total network.

## A common order for each row suffices

Let $r=m-1$. Give the $r$ other positions distinct $b$-bit tags. Each function $f$ from the positions to $b$-bit strings gives a row by concatenating each tag with its value. There are $2^{br}$ rows. Probing row $f$ with all $r$ tagged values of $g$ succeeds throughout precisely when $f=g$.

Fix an order of the $h$ physical query edges. Consider any nonempty collection of $L$ tagged rows on which all consistent source-to-sink paths visit query edges in that order, possibly skipping some. Build a DAG with exactly $h$ query edges, each with its own endpoints. Add source and sink as bookends. For each row, [split the original consistent paths][split], over all completions, just before and after every query edge. Record the distinct gaps between consecutive query edges, including the boundary gaps. A gap records its two ports and the exact sequence of nonquery edges, possibly empty. Record a gap once per row, regardless of how many paths used it.

For each gap add a private path between the corresponding ports checking that entire row. All these connections go forward. On a fixed row and completion, splitting and concatenation are inverse. Each new complete path uses only gaps of that row. Gluing them gives a consistent original walk, necessarily a path by inputwise acyclicity. Its query cuts recover exactly the chosen gaps. In particular this preserves multiplicity even with parallel edges. Outside the selected rows the new program rejects. Applying the [identification lemma][id] to the function of this DAG, using [unit weights][weights] over the rationals or the two-element field, gives

$$
h+1\ \ge\ 0.27\log_2 L/\sqrt r.
$$

If $h\le r$, even the number of possible rank maps for the query edges is at most $m^h$. Thus some order works on at least $2^{b(r-h)}$ rows under the middle condition. Substitution gives

$$
h\ \ge\ \frac{0.27 b\sqrt r-1}{1+0.27 b/\sqrt r}.
$$

For $h>r$ this inequality holds directly. As $b$ grows the denominator tends to one. Summing over disjoint words leaves the same asymptotic rate. In fact if $h=O(\sqrt{bm})$, at most $2^{bh+(h+1)\sqrt r/0.27}=2^{o(br)}$ tagged rows can admit *any* common order. On all other rows the precedence constraints from real paths contain a directed cycle. Extra cycles in unreachable components cannot account for the saving.

## A sharp lower bound with only inputwise acyclicity

For a row, make a Boolean table indexed by the source or a query head and the sink or a query tail. Each of its $(h+1)^2$ entries records reachability through nonquery edges only. For parity record the count modulo two instead. Empty gaps count. All nonquery edges consistent with the row form a DAG since they survive every completion. To recover the answer on a completion, sum over lists of distinct enabled query edges, including the empty list. Multiply the gap entries along each list, using Boolean OR and AND for reachability or addition and multiplication modulo two for parity. Every complete walk is a path, so cutting and gluing count exactly. There is no need for one order across completions.

The table must distinguish all tagged rows, giving $(h+1)^2\ge br$. This is the [classical count][classical] for reachability. The parity version here uses the extra inputwise hypothesis.

## Matching upper bound on this very predicate

A wire controlled by any set of outside assignments stands for disjoint private paths checking each allowed assignment in full. For a fixed row it behaves as exactly one edge or none, with no charge to $Y$. Broken pieces cannot create a cycle or a complete path, since the internal vertices are private. Accept immediately on a duplicate outside. Otherwise the problem is membership of $Y$ in a set of $r$ words. We combine the [earlier sparse address trees][prior] with the [source's induced matchings][match] for a different problem, [Theorem 6.1(c)][lookup].

### Store singletons in shrinking tables

It suffices to treat $b\ge128$. Smaller inputs admit direct comparison. Let $t=\lceil b/8\rceil$. Start with capacity $R=2^j$ at $j=b$, descending by one in $j$ while $j>b/3$. Choose the hash anew for the words still remaining in this row. A cell stores its unique word if it has one, and is empty otherwise. Carry all words involved in a collision to the next stage. Compare the final residual list of at most $2^{\lfloor b/3\rfloor}$ words directly. Each query tries the stages in order until a hit or exhaustion.

The address is $(\mu,p,q)$ of bit lengths

$$
t,\quad a=\lfloor(j+6-\lceil\log_2 D\rceil)/2\rfloor,\quad c=j+6-t-a.
$$

These lengths are nonnegative. The tag $\mu$ consists of independent uniform linear forms on $Y$ over the two-element field. The other two parts come from independent sparse parity trees of depths $a,c$. All copies of a given tree and tag use the same choices for that row and stage.

For a tree of depth $l$, at level $v$ starting at zero use $512(l-v)$ slots. In each slot draw a uniform shift $s$ modulo $D$ and a fair coefficient $e$, independently of all other slots and the tag. At node $i$ the contribution is $eY_{(i+s)\bmod D}$. Branch on the parity of the contributions. The draw is shared by all nodes of that slot.

For two distinct words at distance $d\ge D/256$, conditional on reaching a common node, the probability of staying together is

$$
\frac{1+(1-d/D)^{512(l-v)}}2\le\frac{1+4^{-(l-v)}}2.
$$

Indeed, if any difference is sampled a fresh fair coefficient makes the difference parity uniform. Also $(255/256)^{512}<1/4$. As $\prod_{k=1}^l(1+4^{-k})\le 2-4^{-l}$ by induction, the full address collision probability is at most $4/2^{t+a+c}=1/(16R)$. For closer partners, the tag alone bounds it by $2^{-t}$. Their number per word is at most

$$
256^{D/256}(1+1/256)^D\le 2^{10D/256}=2^{5b/64}\le 2^t/16,
$$

by weighting the binomial sum and using $(257/256)^{256}<4$. The union bound gives at most $1/8$ collision probability per word. Averaging supplies a fixed choice leaving at most $R/8$ words, more than enough to halve capacity. Choose separately for each row, then use outside guards. No random bits are used by the resulting network.

### Share the reverse trees without allowing a false match

Assign the $D$ comparison positions distinct pairs $(g_i,k_i)$ with $g_i<16$ and $k_i<t$. This is four copies of the [source matching][match], since $D\le16t$. Define

$$
L(\mu,i)=(i,\mu_{k_i}),\qquad B(\mu,i)=(g_i,\mu\oplus e_{k_i}).
$$

If $L(\nu,k)=L(\mu,i)$ and $B(\nu,k)=B(\mu,j)$, then $k=i$. Also $k_i=k_j$, since otherwise the two tags disagree at $k_i$. Hence $j=i$ by the group and position, and $\nu=\mu$.

* At test $i$ compute $\mu_{k_i}$ and $\sigma=Y_i$. Enter the forward $p$ tree indexed by $L(\mu,i),\sigma$.
* For each proposed tag $\nu$ and position $k$, connect the leaf $p'$ of tree $L(\nu,k),\sigma$ to leaf $q'$ of a reversed $q$ tree indexed by $B(\nu,k)$ and an outcome. The outside guard enables the success wire exactly when the cell $(\nu,p',q')$ is occupied and its stored bit $k$ is $\sigma$. Otherwise it enables the failure wire.
* From the root of a reversed tree indexed by $B(\mu',j)$ and either outcome, allow a return for each such pair $(\mu',j)$ only after checking $\mu(Y)=\mu'$. Success continues to comparison $j+1$, or accepts after the last bit. Failure advances to the next table or final residual comparison. **Both exits must check the tag.**

For the fixed row and trial word, the forward traversal fixes $p'$, and tracing backward from the reversed root fixes $q'$. The return test and matching identity leave exactly one complete transit through a comparison, with its true outcome. Every return stays on the correct comparison index. All other branches stop short. Any directed cycle would have to use a return, and the complete transits around that cycle would strictly increase the comparison index or the table index. This excludes cycles even away from the source. Each queried word has one complete decision path and it accepts exactly on membership.

### Count physical edges, including the ones unused on the current input

A dense parity check costs $O(D)$ query edges by keeping the partial parity in two states. Use outside guards to select or bypass each bit. For one sparse slot at level $v$, allocate $\lfloor 2^v/D\rfloor+1$ banks of $D$ coordinates, with four literal edges per coordinate for the two states and two bit values. Node $i$ uses bank $\lfloor i/D\rfloor$ and coordinate $(i+s)\bmod D$. At a fixed row this route is injective, so guards into and out of the banks cannot splice paths from different nodes. With coefficient zero use a guarded bypass. Use separate banks for separate slots. Reversing a copy of this graph preserves the unique complete traversal between the chosen leaf and root.

One tree of depth $l$ thus costs $O(Dl^2+2^l)$, since $\sum_{v<l}2^v(l-v)<2^{l+1}$. There are $O(D)$ forward and $O(2^t)$ reverse trees. All tag comparisons together cost $O(D^2 t 2^t)$ using private parity computations for each candidate return. The numerous table wires depend only on the outside data and the names of their endpoints. They add zero query edges.

The two leading costs satisfy $D2^a\le8\sqrt{DR}$ and $2^{t+c}\le\sqrt{512DR}$ by the choice of lengths. Summing these over the descending capacities gives $O(\sqrt{bm})$. Every other term is bounded by a polynomial in $b$ times $2^{\lceil b/8\rceil}$, except the final direct comparisons which cost $O(D2^{b/3})$. Both are $o(\sqrt{bm})$. All sums count the edges in one fixed graph. Only outside guards depend on the row.

## A four-word check of the order obstruction

[check.py](check.py) uses $b=2$, $Y$ the trial word, and two small tables. Number bits from zero, least significant first. The tag consists of bits 0 and 1. In table one, both other addresses are bit 3, intentionally leaving some collisions. In table two they are bits 2 and 3. The second address triple is injective. Group and position are the quotient and remainder of the comparison index by two. This is a small wiring test, separate from the large-parameter hash calculation.

The program has 304 trial-word contacts. Its outside guards abbreviate 1,052,672 private paths, each with twelve literal edges. For the same other words $(0,3,8)$, the two unique accepting paths on trials 0 and 3 visit **the same two physical contacts in opposite orders**. They are the bit-3 edges for value zero in two successful reverse trees of the first table. The reversed order forces a cycle even with those outside words fixed.

All 65,536 inputs leave DAGs and exactly one complete decision path. The checks group outside assignments by their actual table behavior and retain multiplicities. They topologically sort all vertices, including unreachable ones. The sort is on the graph with guards compressed. Expanding a guard adds only private paths or broken fragments, as above. The [output](expected-python.log) also includes exact checks on the probability constants and 17,580 choices of the lengths.

## Replay and proof boundary

[assemble.sh](assemble.sh) extracts the CC0 source predicate, word type and matching definitions and proofs verbatim from the pin. [Order.lean](Order.lean) proves the decomposition of the real predicate, tagged probes, order-class count and the lower bound for any determining Boolean gap table. [Wires.lean](Wires.lean) proves uniqueness of a complete transit, strict increase on the compressed steps and exact membership in the selected cell. [Seeds.lean](Seeds.lean) proves the singleton-or-residual identity and the existence of a good seed under the two pair-collision bounds. The graph-to-table argument, transformations of paths, probability estimates, general graph implementation and asymptotic accounting are written proofs. This does not rebuild the upstream lower bound or formalize the full network in Lean.

With absolute paths to the pinned source and audit checkouts, Lean 4.34.1 and Python 3.10 or later, run

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$AUDIT/audit-dec27/model155/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/model155/verified.log" fresh.log
~~~

The [runner](replay.sh) compares [18 axiom reports](expected.log) and the separate finite log. The [second replay](verified.log) matches.

[models]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/models.tex#L5-L21
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L27-L33
[dup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Functions.lean#L19-L24
[charge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/TwoEqualWords.lean#L47-L65
[exact]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/rank.tex#L3-L10
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Basic/Networks.lean#L127-L140
[id]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/RankBound.lean#L127-L143
[classical]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/NechiporuksMethod.lean#L20-L55
[match]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/StorageAccess/Cycles.lean#L20-L46
[lookup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/StorageAccess/Cycles.lean#L135-L171
[reads]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Method.lean#L24-L25
[paths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L63-L86
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/TwoEqualWords.lean#L86-L94
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/rank.tex#L49-L68
[prior]: ../../v1-audit/155/Review.md
