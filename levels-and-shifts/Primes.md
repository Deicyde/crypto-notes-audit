# Note 141 — exactly when an extra prime can change the answer

**Seven Boolean variables suffice.** At level 3 the algorithm accepts the unsatisfiable instance below with prime limit 2 and rejects with prime limit 3. Both limits meet the size requirement. The language is outside the Taylor hypothesis, as [proved upstream](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Examples.lean#L36-L65). There is no counterexample here to Theorem 1.2.

## A concrete test

Label the nonzero vectors of $\mathbb F_2^3$ by their binary numerals 1 through 7. Require exactly one true bit on each of the following seven triples.

```text
123   145   167   246   257   347   356
```

Each variable occurs three times. A solution would give $3\sum_i x_i=7$. More strongly, a normalized test modulo 3 would give the same equality on the singleton weights of the event “bit equals one”, by marginalizing every triple. This is impossible. Fixing any tuple normalizes the total mass, so the first round deletes everything.

For the test modulo 2, keep exactly those tuples with at most one true bit, requiring exactly one on the seven lines. Given any target tuple in this family, choose a linear functional $\lambda$ with $x_v=1+\lambda(v)$ equal to the target bits. This is possible because the only dependent sets of at most three distinct nonzero vectors are the lines, where an odd target sum gives precisely the required dependency.

On any tested set $U$, give mass $x_v$ to the tuple with its only true bit at $v\in U$, and mass $1-\sum_{v\in U}x_v$ to the all-zero tuple. All other weights vanish. These distributions marginalize correctly, fix the target and give mass zero to the all-zero tuple on each line. They therefore pass the [actual fixing tests](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L65-L94). Conversely, each pair lies on a line, so its two bits cannot simultaneously be true in any fixed tuple.

| Level | Prime limit | Initial count | After round one | Answer |
|---:|---:|---:|---:|---|
| 3 | 2 | 344 | 211, stable | Yes |
| 3 | 3 | 344 | 0 | No |
| 4 | 2 | 624 | 0 | No |

The final row has a short proof. For any point take a line missing it. On the four-point set, the mass where that point is true equals the sum of its joint true masses with the three line points. Every such pair mass is zero by its own line. Thus all singleton true masses vanish, contradicting normalization on any line.

## A sharp boundary for arbitrary finite languages

Let $q\ge1$ be the domain size and $\max(2,q)\le d<d'$. Fix a level $k$. If there is no new prime in $(d,d']$, the tests coincide. Otherwise **some instance has a different yes/no answer exactly in these ranges**.

| Domain size | Levels where a difference is possible | Sufficient relation arity |
|---|---|---|
| 1 | None | — |
| 2 | $k\ge3$ | 3 |
| $q\ge3$ | $k\ge2$ | 2 |

All positive cases use a fixed language for that row and domain size. The instance may depend on the level and prime. This boundary is a written argument using [upstream lemmas](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L29-L56).

**Why the other cases agree.** On a singleton domain, only one tuple exists on each scope. A violation visible within the level prevents any normalized test. Otherwise these tuples are already stable. For any domain at levels 0 and 1 one only checks the visible nullary and unary restrictions. Nonempty allowed sets permit independent point masses fixing each requested value.

For two values at level 2, take a nonempty stable family for the smaller limit. Each allowed pair relation projects onto both singleton supports by [consistency](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/stable.tex#L51-L56). To fix a target, start with its witness over $\mathbb F_2$. Each normalized singleton marginal is a point mass, since two elements of $\mathbb F_2$ sum to one only as 0 and 1. Keep those singleton choices over any other prime.

View each pair support as a bipartite graph on the two sets of allowed values. It has no isolated vertices. If connected, any prescribed row and column sums with equal totals can be realized over any field. Use a spanning tree, placing the required sum on each leaf edge and subtracting it from its neighbor before removing the leaf. If disconnected, it is a matching of two edges. The selected singleton values are matched since they were compatible modulo 2, so use the corresponding point mass. For a fixed pair target use that target's point mass directly. Different pair scopes share only singleton and empty marginals. This supplies a fixing witness over every additional prime. The [stable-family criterion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algorithm.lean#L27-L31) gives agreement.

### Why every new prime matters in the remaining ranges

Pick a prime $p\in(d,d']$. By [smaller_primes_fail](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Examples.lean#L92-L124), take an unsatisfiable system of [ternary linear equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/LichterPago/Statements.lean#L13-L23) over $\mathbb F_p$ accepted through prime $p-1$ at level $3k$. This auxiliary system uses the lemma's below-domain cutoff. The **output** instances have the stated legal cutoffs.

Encode the system with Boolean bits and the single relation $R(a,b,c)$ meaning exactly one true bit. Introduce bits $X_{v,a}$ for each value $a$ of each old variable $v$, and $Y_{e,t}$ for each satisfying ordered triple $t$ of an equation $e$. Enforce

$$
\sum_a X_{v,a}=1,\quad \sum_t Y_{e,t}=1,\quad
\sum_{t:t_j=a}Y_{e,t}=X_{v_j,a}
$$

for each equation position $j$ with variable $v_j$. Implement the constants by $R(z,z,o)$, forcing zero and one. [Repeated arguments are allowed](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L22-L26). Compute each sum by a chain of binary additions starting at zero. The gate $u+v=w$ is $R(u,v,c)$ and $R(w,c,z)$ with a fresh bit $c$. To equate a sum $s$ to $b$, use $R(s,c,z)$ and $R(b,c,z)$ with a fresh $c$. This includes empty sums. The intended indicator values extend to all gates since no partial sum exceeds one.

For $q\ge3$ replace each exactly-one gate occurrence by a fresh selector $s\in\{0,1,2\}$ and three binary constraints $B_j(s,b_j)$, where $B_j$ consists of the three pairs $(i,[i=j])$ for $i=0,1,2$. The three relations never use any extra domain values. With repeated bits, the constraints on the same pair apply simultaneously. In particular the constant gadget still forces zero and one.

**Rejection with $p$.** On every gate the expected sum of the three bits equals one. In the binary version this follows by equating each bit's weight at one to the selector weight at its position. The constant gadget fixes the two constants even in this version, because the two constraints on $(s,z)$ allow only the third selector value with $z=0$. Additions and equalities therefore hold on singleton expectations. Writing $m$ for the weight at one, assign $v$ the field element $\sum_a a\,m(X_{v,a})$. Each old equation holds by taking the weighted sum of its satisfying triples with weights $m(Y_{e,t})$ and using the displayed equations. This contradicts the original choice of system. No fixing test can succeed over $\mathbb F_p$, even before pruning.

**Survival at every smaller prime.** Use the [stable family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Algorithm.lean#L68-L99) for the old instance. Each new variable is a function of at most three old variables. Use the intended indicators, partial sums, complements and gate selectors. Declare all auxiliary variables of an equation to depend on its whole scope, with arbitrary default outputs when the equation is violated. Variable-only sums depend on their own variable and constants on none. Every gate crossing between an equation and a variable includes an auxiliary or selector carrying the entire equation scope, including for an empty sum.

For any set $T$ of at most $k$ new variables, take the union $S(T)$ of these declared dependencies. It has size at most $3k$. Use as allowed tuples the images on $T$ of the old family on $S(T)$. They satisfy every visible gate, since all required old equations are then visible. To fix a target, choose an old preimage and a fixing pseudodistribution for it. On **every** new scope $U$ push forward its old marginal on $S(U)$. These marginals agree under restriction because the dependencies are nested for nested scopes. They fix the target and have the required support. This proves survival at the lower limit even after repeated deletions.

## What reaches the tractable case

For Taylor languages at levels certified by the [main theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L45-L61), increasing the prime limit cannot change the answer. Every real solution survives every prime. A rejection cannot become acceptance by adding tests. Choosing a different deletion order also cannot affect the fixed point. A tuple with no witness keeps failing after further deletions, and no step can delete any member of a stable subfamily. Thus the level bound for the smallest legal limit already works for all larger limits. Likewise [the two thresholds in #37](Levels.md) do not produce differing solvability results.

Level choice can still matter on a tractable instance below the guaranteed level, even with all constraints visible. Consider the six 2-SAT implications $x\to y\to z\to\neg x$ and $\neg x\to u\to v\to x$. They are inconsistent. At level 2 every pair has a connected support graph, since each pair loses at most one assignment. The spanning-tree argument fixes any allowed tuple over every field. All 45 tuples survive. At level 3 the [Boolean theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L37-L39) gives rejection.

The [singleton suggestion in #38](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L17-L29) remains a caller error if implemented as $d=1$. The test then checks no prime, so it accepts exactly when the empty assignment satisfies the nullary constraints. Use $d=\max(2,q)$. A singleton domain then gives the correct answer as soon as every constraint scope is visible.

## Exact checks

Run `python3 -B tests.py` and compare the [log](tests.log). The [checker](tests.py) uses only the standard library. It solves the homogeneous marginal equations with disallowed tuples set to zero, including equations for missing parents. On each scope a unit vector at tuple $z$ is attainable exactly when its coordinate form is outside the span of the other coordinate forms. This tests every possible fixed tuple by exact modular elimination. The finite runs check the examples, while the general boundary uses the written reductions above.

Run `python3 -B gates.py` alongside `tests.py` to check the [local encoding](gates.py). It checks all five ways of repeating inputs to a selector, the Boolean addition and equality gates, and every ternary equation over the fields of orders 3 and 5. It verifies the indicator assignments and checks that each decoded field equation lies in the row span of the encoded marginal equations. See the [gate log](gates.log). The starting systems in the general argument come from the cited upstream theorem.
