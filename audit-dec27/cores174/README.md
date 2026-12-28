# Note 174 · The 15-line cutoff and the other half of the title statement

**No defect found in Theorem 1.1 or its title corollary.** The [earlier count](../../v1-audit/174/Cores.md) treats $0<\delta<\varepsilon/10$. The [formal title statement][goals] also quantifies over every fixed $\delta\ge\varepsilon/10$. In this range its only exceptions are satisfiable formulas. Almost every such formula has just one solution. The first two corrections to that count come from pairs of neighboring solutions and complete four-point squares.

Fix $0<\varepsilon<1$, $n\ge3$, $m=\lfloor n^{2-\varepsilon}\rfloor$. Write

$$
\mu=2^n(7/8)^m,\qquad A=n\left(1-\frac{3}{7n}\right)^m.
$$

For $\delta\ge\varepsilon/10$, the probability of failing the per-formula condition in `NearlyQuadratic` is

$$
\mu\left(1-\frac A2+\frac{A^2}{8}+o(A^2)\right).
$$

This is an independent check of the scope of the quantifiers. The paper only needs the probability to vanish. The proof below uses neither the expansion lower bound nor the earlier count of short proofs.

## Which event is being measured?

The [paper][intro] and `RandomFormulas` in [Lean][goals] bound the size of **every** refutation in either system. This universal condition holds on a satisfiable formula. `NearlyQuadratic` additionally requires unsatisfiability, which the [proof][title] supplies separately. Its size threshold is $S=2^{n^{\varepsilon/10-\delta}}\le2$ in the range considered here.

In fact, every refutation of a sampled 3-CNF has at least **15 lines**, including inputs. Since [the inequality][needs] is non-strict, for any threshold through 15 the size condition holds on every sample and the conjunction fails exactly on satisfiable ones. The [sample][sample] has three distinct variables per clause. Every unordered signed clause has the same $3!$ orders and the $m$ draws are independent, with repetitions allowed.

## Minimum size, including reuse of earlier lines

[Floor.lean](Floor.lean) works with the original [derivation][deriv], [binary inference][rule] and [clause semantics][clause]. It proves a stronger necessary condition even for a 16-line refutation.

* `extract` starts with a list of $r$ requested lines among $s$ available lines. It finds a list $\Psi$ of input clauses entailing the requests with $2|\Psi|\le s+r$. Membership in the input is required for each clause. The list can contain repeats. Work backwards through the derivation. Skip an unrequested line. For a requested line, remove all copies of it from the requests. An input consumes one available line and at least one request, paying for its weight two. A binary inference adds two premise requests, so $s+r$ cannot increase. This covers sharing, identical premises and unused lines. Requesting just the empty clause gives `core`, an unsatisfiable $\Psi$ with $2|\Psi|\le s+1$.
* For clauses of exactly $k$ distinct variables, `cover` proves $|\Psi|\ge 2^k$ for every unsatisfiable $\Psi$. For a partially fixed assignment, multiply a factor per literal, using 1 when unset, 0 when true and 2 when false. The sum of these products starts at $|\Psi|$. Fixing one more variable preserves the average across the two choices by `splitCost`. At full assignment the sum is $2^k$ times the number of violated clause positions. It is always at least $2^k$, and if the starting sum is $2^k$ then every assignment violates exactly one position.
* Thus `floor` gives $s\ge 2\cdot2^k-1$. Even $s\le 2\cdot2^k$ forces an input family of exactly $2^k$ clauses whose violated subcubes partition all assignments. At width three this gives 15 lines and the eight-clause partition condition through 16 lines. The [same-length conversion][convert] gives the ordinary resolution bound (`ordinary`). A partition alone does not establish a 15-line proof.

## Count nearby solutions

Let $Z$ count solutions. Among unordered pairs of distinct solutions, let $Y,D,J$ count Hamming distances one, two and at least three, respectively. Given that one assignment satisfies a uniform clause, a second at distance $h$ satisfies it with probability

$$
q_h=1-\frac{1-\binom{n-h}3/\binom n3}{7}.
$$

If the support misses their differences, the same seven sign patterns work for both. Otherwise six work for both. [Pairs.lean](Pairs.lean) checks the sign counts (`one` and `both`) with `semantics` relating the test to the source definition. Independence across clauses and counting ordered pairs twice give

$$
\mathbb E Z=\mu,\quad
\mathbb E Y=\mu A/2,\quad
\mathbb E D=\mu B/2,\quad
B=\binom n2 q_2^m,\quad
\mathbb E J=\frac{\mu}{2}\sum_{h=3}^n\binom nh q_h^m.
$$

Put $u=m/(7n)$. Then $u/\log n\to\infty$ and $m/n^2\to0$. We have $q_1=1-3/(7n)$ and $q_2=1-6(n-2)/(7n(n-1))$. Expanding the logarithms gives $A\sim n e^{-3u}\to0$ and $B\sim A^2/2$. We keep **exact** $A$ in the first correction because relative error $o(1)$ there need not give additive error $o(A^2)$.

The chance of hitting the differing coordinates is at least $1-(1-h/n)^3\ge h/n$. For $3\le h\le6$ the same bound is at least $7/n$ eventually, using $h=3$. For $h\ge7$ sum the geometric majorant $(n e^{-u})^h$. Hence $\mathbb E J/\mu=O(n^7 e^{-7u})$ and even $n^2\mathbb E J=o(\mu A^2)$.

## Why a distance-two pair usually gives a square

A diagonal pair determines a unique coordinate square, obtained by varying the two differing bits. Conditional on both endpoints satisfying one clause, there are

$$
M=6\binom n3+\binom{n-2}3
$$

equally likely unordered signed clauses. To exclude either intermediate corner while keeping the endpoints, both differing bits must be in the support (`diagonal`). There are $n-2$ choices for the remaining variable and one forbidden sign pattern per intermediate corner on each such support. These two patterns are distinct. Thus the expected number $U$ of diagonals missing one or both intermediate solutions satisfies

$$
\mathbb E U = \mathbb E D\left[1-\left(1-\frac{2(n-2)}{M}\right)^m\right]
=O(m/n^2)\,\mathbb E D=o(\mu A^2).
$$

Let $W$ indicate that the **entire** solution set equals one square. If a complete square has an extra solution outside it, the corner opposite that solution on the two free bits is at distance at least three from it. Each such distant pair accounts for at most $2\binom n2$ squares, by choosing which endpoint is the corner and which two bits vary. Each square has two diagonals. Consequently

$$
0\le D-2W\le U+4\binom n2 J.
$$

It follows that $\mathbb E W=\mu(A^2/8+o(A^2))$ and $\mathbb E F=o(\mu A^2)$ for $F=D+J-2W$.

## From moments to the exact solution set

Write $I,H,K$ for the indicators of a nonempty solution set, exactly one solution and exactly two adjacent solutions, respectively. The following pointwise bounds avoid assuming that solutions are independent.

$$
|I+Y-Z-W|\le F,\qquad
0\le Y-K-4W\le 2F,\qquad
0\le I-H-K-W\le F.
$$

For a square all errors are zero. Otherwise splitting the $Z$ solutions by parity of Hamming weight into classes of sizes $a,b$ gives $Y\le ab\le Z^2/4$ and $Y+F=\binom Z2$. Thus $2Y\le Z+2F$. For $Z\ge3$ one has $F\ge1$ and $Y\le2F$, using the integer bound $Y\le2$ at $Z=3$ and $Z^2/4\le(2/3)\binom Z2$ for $Z\ge4$. These inequalities and the cases $Z\le2$ give the displayed bounds. `Pairs.lean` checks the arithmetic under the pair-count and bipartition hypotheses in `Counts`, with `correction`, `several`, `adjacent` and `square_correction`.

Taking expectations gives the asserted probability $\mathbb E I$ and $\mathbb E K=\mu(A/2-A^2/2+o(A^2))$. Dividing by $\mathbb E I$, the conditional distribution given a title exception is as follows.

| Entire solution set | Conditional probability |
|---|---|
| One point | $1-A/2+A^2/8+o(A^2)$ |
| Two neighbors | $A/2-A^2/4+o(A^2)$ |
| One coordinate square | $A^2/8+o(A^2)$ |
| Any other shape | $o(A^2)$ |

## Replay and limits

From this directory run `sh replay.sh /path/to/crypto-notes` with Git, elan, Lean 4.34.1 and Python 3.10 or later. [The runner](replay.sh) reads the seven shared modules from the pinned Git object, compiles them and the two checks in a temporary directory with warnings as errors, and compares [Floor.log](Floor.log), [Pairs.log](Pairs.log) and [counts.log](counts.log).

[The integer check](counts.py) enumerates all 256 and 65,536 possible solution sets on three and four variables. It checks the inequalities on every subset. For each $m\in\{0,7,8,20,80\}$ it counts ordered clause lists giving each exact solution set by superset inversion, starting from the number of clauses satisfied by every member of each subset raised to $m$. It verifies the pair moments and the exact count of completed diagonals. These are finite checks. The connection from the sample definition to the clause distribution, the general counting argument, the asymptotics and the application to `NearlyQuadratic` above are by hand. This replay does not build the Mathlib probability development or reprove Theorem 1.1.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/intro.tex#L11-L23
[goals]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L37-L51
[needs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Definitions.lean#L19-L25
[title]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Random.lean#L97-L113
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/RandomCNF.lean#L12-L24
[clause]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L9-L24
[deriv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L10-L15
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L19-L37
[convert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution/Basic.lean#L46-L55
