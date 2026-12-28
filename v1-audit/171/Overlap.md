# Note 171 · Can the sparse lower bound be vacuous on the quadratic example?

**Yes at overlap one, usually no at overlap two.** Draw the [actual sample][sample] with $m=n^2$ and $k=\lfloor\log_2 n\rfloor$. Condition on both [formal hypotheses][defs] of [Theorem 1.2][sparse], taking the degree exponent $c=1$. Write $R$ for the number of distinct clauses. With conditional probability tending to one,

| Maximum overlap | Distinct clauses | Result |
|---|---|---|
| $q=1$ | At most $n(n-1)/(k(k-1))$ | The formula is satisfiable. There is nothing to refute. |
| $q=2$ | $(1+o(1))n2^k$ | The formula is unsatisfiable. The lower bound applies to refutations that exist in [complete systems with false in the basis][complete]. |

This tests a particular conditional use of the theorem. Neither [main claim][paper] fails. The [actual reduction][main] chooses a large enough overlap constant and uses a higher degree exponent. It never needs these two events to be typical.

## What conditioning preserves

A support is the set of variables of a clause. For $k>q$, repeated draws of any one support must have identical signs and order. Given all the supports and the two hypotheses, signs remain independent and uniform **once per distinct support**. Indeed, every allowed choice extends to repeated slots uniquely, with the same number of orders. Counting each of the $n^2$ slots as an independent chance to violate a clause would give the wrong conclusion at $q=1$. The distinction about ordering in [finding 8](../../note-171/Order.md) does not change these asymptotics.

## One shared variable

Fix any allowed support family. Counting pairs gives the displayed bound on $R$, and each variable occurs in at most $D=\lfloor(n-1)/(k-1)\rfloor$ distinct rows. Let $p=2^{-k}$ and let $Z$ count satisfying assignments under the remaining random signs. For two independent uniform assignments write $X_C=1$ if they agree everywhere on support $C$, zero otherwise. Then

$$
\mathbb EZ=2^n(1-p)^R,\qquad
\frac{\mathbb EZ^2}{(\mathbb EZ)^2}
=\mathbb E\prod_C f_C,\qquad
f_C=\frac{1-2p+pX_C}{(1-p)^2}.
$$

Both assignments violate the same signed clause with probability $pX_C$ given their bits. Each agreement bit enters at most $D$ factors. Applying Hölder with exponent $D$ in one bit at a time, padding with ones, bounds the product expectation by $\prod_C(\mathbb E f_C^D)^{1/D}$. Each integration replaces the affected factors by their conditional $D$-norms, so the iterations compose.

Each factor has mean one, variance $p^3/(1-p)^3$ and maximum $1/(1-p)$. Taylor's inequality for its $D$th power about one gives

$$
\frac{\mathbb EZ^2}{(\mathbb EZ)^2}\le
\exp\left(\frac{R(D-1)p^3}{2(1-p)^{D+1}}\right)=1+O(k^{-3}).
$$

Consequently $\Pr[Z=0]=O(k^{-3})$ uniformly, including after averaging over supports.

## Two shared variables

The event is rare even before the degree test. Two independent clauses conflict with probability $b\sim k^6/(6n^3)$, by counting common triples and subtracting the negligible cases with four or more common variables or identical clauses. Put $\delta=m\binom{k}{3}^2/\binom n3=o(1)$. Given any valid prefix, a new draw avoids all its conflicts with probability at least $1-\delta$. Conditional on a length-$i$ prefix passing overlap, any two of its slots have joint density at most $(1-\delta)^{-2}$ relative to fresh independent draws, by fixing the other slots and reinserting the pair. Each single slot is uniform by symmetry. Thus by the first two inclusion-exclusion terms a fresh draw conflicts with this random prefix with probability between $ib-\binom i2 b^2/(1-\delta)^2$ and $ib$. Multiplying the successive survival probabilities gives

$$
\ln\Pr[\mathrm{Overlap}(2)]=-(1+o(1))n k^6/12.
$$

The ordinary first-moment bound on satisfiability cannot simply be divided by this probability.

Put $N=n2^k$, $u=\lfloor(1-1/k)N\rfloor$ and $T=2^k k!\binom nk$, the number of ordered signed clauses. The degree bound implies $R\le N\log_2(n)/k$. For a lower bound on the conditioning probability, require the first $u$ supports to have pairwise intersections of size at most two. This costs a probability factor of at least $(1-\delta)^u$ by the same triple bound.

Given this packing, and even given every other support, the conditional probability that a specified slot contains a specified variable is at most $k/(n(1-\delta))$. Averaging gives the same bound given any earlier slots, so the degree is dominated by a binomial with $u$ trials and that success probability. Its mean is at most $(1-1/(2k))2^k k$ eventually. A Chernoff bound at $2^k k$ and a union bound cost at most $n\exp(-2^k/(8k))=o(1)$. Repeat the first signed clause in all remaining slots. The [formal degree][defs] ignores exact repetitions. The joint conditioning event therefore has probability at least $(1-\delta)^u T^{-(m-u)}/2$.

In contrast, $\Pr[R\le v]\le 2^m m^m T^{-(m-v)}$ for integer $v$, by choosing the first occurrences and a previous slot for each repeat. For any fixed $\eta>0$ take $v=\lfloor(1-\eta)N\rfloor$. Dividing by the lower bound tends to zero since $\ln T=\Theta(k^2)$, $m<2N$ and $u-v=\Omega(N)$. This proves the asserted concentration. In particular, along $n=2^{k+1}-1$ almost half the slots repeat even at overlap two.

For $R\ge 4N/5$, the expected number of satisfying assignments given the supports is at most $\exp((\ln 2-4/5)n)$. This proves unsatisfiability with high conditional probability. Apply Theorem 1.2 with $\epsilon=1/2$ and any fixed Frege system, depth and polynomial budget.

## Finite check

At $n=8,k=3,m=64$, overlap one allows at most eight distinct rows. Even eight cannot cover all assignments by violations. They would need 28 intersecting pairs of supports, but the degree bound of three from pair counting permits at most 24. At overlap two the exact conditional mean of $Z$ is below 0.201 in Lean's ordering convention, so the unsatisfiability probability exceeds 0.799. [Python](overlap.py) counts support families and onto maps, checks second moments on sample packings, verifies a concrete unsatisfiable draw on all 256 assignments, and checks the degree and probability margins at twelve larger sizes. Run **python3 -B overlap.py** and compare with [the log](overlap.log). The limit arguments are by hand.

[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Definitions.lean#L23-L31
[sparse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L22-L34
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/intro.tex#L13-L28
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Main.lean#L78-L95
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Tests.lean#L22-L37
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/RandomCNF.lean#L12-L24
