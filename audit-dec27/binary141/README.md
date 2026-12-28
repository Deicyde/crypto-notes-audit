# Note 141 · Which primes are indispensable for binary constraints?

**Every prime $p$ with $p^2\le d$ is indispensable for a uniform result at arity two.** Fix such a prime. There is one finite binary language on $p^2$ values with a Taylor polymorphism such that for **every** level $k$ an unsatisfiable instance passes all the prime tests other than $p$, even together. At every $k\ge2$, including the test at $p$ deletes every tuple in the first round on that instance.

This checks [Theorem 1.2][paper] at its minimum arity bound. The theorem retains all these tests and stands. The [earlier comparison](../primes141/README.md) proves necessity for every $p\le d$ at arity at least three. The new bound gives a sharp dimension threshold for affine relations on vector spaces over $\mathbb F_p$. The [subsequent general upper bound](../limit141/README.md) resolves the remaining binary case at the certified levels. See also the [small-domain result](../local141/README.md) for two and three values.

The [formal statement][statement] chooses the level threshold before the instance. Accordingly our language is fixed for each $p$, while the instance can grow with $k$. No unsatisfiable finite instance could keep passing all levels with even one nonzero test field, since a level covering every variable would include the full scope.

## Encoding the equation list

Use the [upstream existence theorem][existence] at level $m=\max(3,4k)$ over $\mathbb F_p$. It supplies an unsolvable list of [linear equations on triples of variables][equations] with the following [row data][looks]. For each set $S$ of at most $m$ old names there is a list of rows $L_S$, indexed by the same finite type. Each row satisfies every equation visible on $S$. For $W\subseteq S$, the restriction of the rows on $S$ agrees with the rows on $W$ after a permutation. The common number of rows and every positive count of an assignment on its scope divide $p^n$, where $n$ is the number of old names. In particular the lists are nonempty.

Define the domain $D=\mathbb F_p^2$. Take the finite language consisting of the binary relations

$$
R_{f,g}(u,v)\quad\Longleftrightarrow\quad f(u)=g(v)
$$

for all affine maps $f,g:D\to\mathbb F_p$. This choice is independent of the equation list. Coordinatewise $M(x,y,z)=x-y+z$ preserves every relation since affine maps commute with $M$. Also $M(x,x,y)=M(y,y,y)=M(y,x,x)$, covering all three positions in the [Taylor definition][taylor].

If the three coefficients of an old equation are all zero, its right side must be zero. The scope has size at most three and has a row, so any other right side is impossible. Drop these tautologies. In every remaining equation occurrence $e$, permute positions to put a nonzero coefficient last, then solve for the last value. Write its three names as $v_{e,1},v_{e,2},v_{e,3}$ and the resulting equality as

$$
x_{v_{e,3}}=A_e x_{v_{e,1}}+B_e x_{v_{e,2}}+C_e.
$$

Use one new variable per equation occurrence. Its value $(a,b)$ represents the three entries $a,b,A_ea+B_eb+C_e$. Call these three affine maps $f_{e,i}$. Whenever $v_{e,i}=v_{h,j}$ add the constraint $R_{f_{e,i},f_{h,j}}(e,h)$. This includes $e=h$ when an equation repeats a name. The source [permits repeated arguments][input]. Even if a name occurs twice, solving for a position with nonzero coefficient and then enforcing the equality of the occurrences is valid.

Any solution of the binary instance therefore gives a well-defined value to each occurring old name. Read any occurrence and extend arbitrarily on unused names. The decoded triples satisfy every original equation, a contradiction. Conversely any old solution would encode by reading the first two positions. [Lean checks encoding, gluing and operation preservation](Binary.lean#L8-L99).

## Why four times the level suffices

For a set $T$ of new variables, let $P(T)$ collect their first two names and $F(T)$ all three names per equation. These are sets, so shared occurrences count only once. For $|T|\le 2k$, take the rows of $L_{P(T)}$ and read the stored pair at each $e\in T$. Call the resulting list $H_T$. We have $|P(T)|\le4k$.

1. **Restrictions.** If $T'\subseteq T$, then $P(T')\subseteq P(T)$. The same row permutation that works on the old scopes works for the new lists.
2. **Positive counts.** Two rows give the same tuple on $T$ exactly when they agree on $P(T)$. Every old name in that set occurs in a stored slot. Thus the multiplicity of a supported tuple on $T$ equals the multiplicity of one old assignment on $P(T)$, and still divides $p^n$. This avoids any assumption about sums of powers of $p$ after projection.
3. **Legality.** For $|T|\le k$, each row on $P(T)$ agrees there with a row on $F(T)$ by the permutation property. Since $|F(T)|\le 3k$, the latter row satisfies the old equations in $T$. Reading the recovered third entries consequently satisfies every visible binary constraint. Legality is needed only through $k$. Larger lists up to $2k$ provide the joint counts for conditioning.

These are the [scope and count lemmas](Binary.lean#L101-L199). In the [upstream definition][row], each row is formally a full assignment. Only the values on the named scope are used. The new full assignment can simply read the first two names for every equation from that same old row. The permutation property applies on the smaller scope, with no compatibility requirement on the remaining values.

Let $Z$ consist of all supported tuples of $H_T$ for $|T|\le k$. It contains the empty tuple and lies inside the [initial partial solutions][test]. Fix any $z\in Z$ on $T$. For $y$ on $U$, $|U|\le k$, set

$$
\mu_U(y)=
\frac{\#\{i:H_{T\cup U}(i)|_T=z,\ H_{T\cup U}(i)|_U=y\}}
{\#\{i:H_T(i)|_T=z\}} .
$$

The denominator is a unit in every field of characteristic different from $p$, and more generally in any commutative ring in which $p$ is a unit. Adding one name and summing over its possible values partitions the rows. Restriction then recovers the old numerator, including when the added name is in $T$. Positive counts in the numerator imply support on $U$, so the weights vanish outside $Z$. On $T$ the whole table is the point mass at $z$. These are precisely the [three tests][test]. Compare the source's [conditioning lemma][condition], which uses finite coefficient rings.

Every member of this nonempty family passes against the family itself for all the stated coefficients. Enlarging the family only relaxes the zero requirements. Inducting over deletion rounds therefore keeps the entire family, and the finite deletion process stabilizes. This is the [source criterion][criterion] applied to the reduced collection of primes. The argument also works for a collection of rings as a mathematical test, without a running-time claim.

### Why the missing prime rejects immediately

Take $k\ge2$ and suppose a witness over $\mathbb F_p$ passes against the initial family for any target. The fixing and marginal equations make the total weight on every scope one. At every new variable use the coordinatewise weighted mean of its singleton values as its proposed assignment in $D$. For each constraint on two different variables, its joint table is supported on the affine equality defining that constraint. Taking weighted sums preserves the equality, including its constant term because the total weight is one. Marginalization identifies the resulting two means with the singleton means. For a repeated argument take the singleton table directly. Thus the means solve the instance, which is impossible. No witness can pass.

### Where the dimension matters

In dimension one the binary affine case has a different answer. On $\mathbb F_p$, a nonempty affine relation of arity two is the whole plane, a point, or a line. A line either fixes a coordinate or describes an affine bijection between the two variables. Repeated arguments reduce to unary constraints. At level at least two, any nonzero test field suffices for this class.

Indeed, in a nonempty stable family any passing witness normalizes every table to mass one. This excludes empty constraints and supplies a supported singleton at every variable. In each connected component of the bijection constraints, take such a singleton at one variable and a witness fixing it. The two-variable tables show that adjacent singleton tables are pushforwards under the bijections. A point mass propagates to every vertex, including around all cycles. The singleton values satisfy every pin, also those imposed by a binary constraint, by support and marginalization. Combine the solutions of the components. With no variables only nullary constraints remain. Conversely a solution always supplies consistent point masses. This proves that dimension two is the first possible failure over vector spaces with affine binary relations.

## A four-variable example where one level changes the decision

Apply the encoding to the six edges of $K_4$, oriented from smaller to larger vertex. Require outgoing minus incoming flow to equal $1$ at the first vertex and $0$ elsewhere. The total would be $0=1$. Each of the four new variables encodes the three incident edge values using the first two. Each pair of vertices shares one edge, and any two incident values determine the remaining one. This is the binary version of the [earlier six-variable example](../primes141/README.md#six-variables-where-one-extra-level-changes-the-answer).

At level two with $p$ invertible, **all $1+4p^2+6p^3$ initial tuples survive**. For a fixed target on at most two vertices, pin every edge value it gives. These pins agree on shared edges. Work in integer weights with total $p^2$ until the final division.

* At each targeted vertex use the point mass of weight $p^2$ on its prescribed value. At every other vertex give each allowed incident triple $x$ weight
  $1+\sum_{e\text{ pinned at this vertex}}(p\,\mathbf1_{x_e=t_e}-1)$, where $t_e$ is the pinned value.
* Each value of an edge appears $p$ times at either end. Each pair of incident values appears once. Thus each correction has zero total and zero sum on every fiber of a different edge. The two endpoints have matching edge totals, namely $p^2$ on the prescribed value and zero elsewhere for a pinned edge, or $p$ on each value for a free edge.
* For a shared value, write $L_a,R_b$ for the two sets of weights in that fiber, each of total $M$. Choose one anchor $a_0,b_0$ on each side, using the target value if present. Put
  $J_{ab}=L_a\mathbf1_{b=b_0}+R_b\mathbf1_{a=a_0}-M\mathbf1_{a=a_0,b=b_0}$
  within the fiber and zero between different fibers. This has exactly the given row and column sums even for $M=0$. It fixes a targeted pair exactly. [Lean checks this signed table](Transport.lean#L5-L53).

Use $p^2$ for the empty scope and divide everything by $p^2$. The resulting tables meet marginal, support and fixing requirements. Negative entries are allowed by the algorithm.

At every level at least three, **any nonzero test field suffices to reject** this example. Suppose a pair is fixed. Its extension to either third vertex is unique because the two incident edges from the fixed pair are specified. This uniqueness holds for every possible pair value, so a zero marginal at a different pair value cannot conceal cancellation among extensions. Both triple tables are forced point masses. Their singleton marginals at the two remaining vertices prescribe conflicting values on the last shared edge, since agreement would solve all four equations. The table on that last pair would give equal distributions on the shared edge, a contradiction. Every pair target fails in round one. In the next round a normalized table on any such pair is impossible. The full test including $p$ already rejects at level two.

## Replay and scope

From this directory run `sh replay.sh > run.log` and `cmp run.log verified.log` under Lean 4.34.1 and Python 3.10 or newer. The [script](replay.sh) treats warnings as errors and compares [20 axiom reports](expected.log) and [the exact finite checks](check.log). See [the combined output](verified.log).

* [Binary.lean](Binary.lean) uses lists to represent scopes and explicit inverse maps for row permutations. For the pinned finite-set definitions take lists without duplicates for requested scopes and let old table lookup ignore repetitions. The length estimates allow duplicates inside the constructed lists. To compute counts, enumerate each old row index once. The file proves the general combinatorial reduction under the given table hypotheses. The affine identity is checked over integers and reduces modulo $p$.
* [Transport.lean](Transport.lean) proves the two margin identities and the fixed-pair calculation for arbitrary integer weights. [check.py](check.py) tests all five equality patterns for a triple, the restriction permutations via their multiplicities at $k=1$, the signed tables for every level-two target, and both conflicting extensions for every pair at $p=2,3,5,7$. The $k=1$ test uses $p^4$ rows on each old scope of up to four names. It enumerates the assignments satisfying every visible star with equal repetitions and verifies the projections directly.
* The translation to the source's finite sets, use of the upstream existence theorem, ring conditioning, characteristic-$p$ and dimension-one arguments, and general $K_4$ analysis are written proofs. The replay imports Std and does not rebuild the original project or its expander construction. This is a test of the prime hypothesis in a modified algorithm. The [printed algorithm][algorithm] includes the prime.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L42-L65
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L17-L40
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L15-L35
[existence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Tseitin.lean#L156-L185
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Statements.lean#L13-L23
[looks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Tseitin.lean#L20-L24
[taylor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L33-L47
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L14-L31
[row]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/LocalDistributions.lean#L15-L24
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L49-L94
[condition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/LocalDistributions.lean#L103-L139
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algorithm.lean#L16-L31
