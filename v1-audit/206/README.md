# Note 206 · How much success does the decoder need?

**Verdict.** The [paper][paper] and [Lean][decoder] require **one positive lower bound on success for the whole code**. It may shrink with the code, but must work for every message, requested symbol and allowed corruption. I found no discrepancy affecting [Theorem 1.2 or the superpolynomial length conclusion][statements]. The distinction matters. If success need only be positive separately on each input, a linear-length example can pass under the continuum hypothesis.

## The actual proof

A [decision tree][tree] may adapt to exact replies. Lean requires a measurable event of coins of mass at least $\varepsilon$ on which the answer is correct. For a measurable success set this is [ordinary probability][event]. Even a bound on distinct positions only on successful runs [suffices][prune].

Fix a symbol $j$ and an erased set $Z$ of size at most $\rho n$. Suppose no set $\sigma$ of at most $q$ surviving rows spans the coordinate functional $e_j$. For each such $\sigma$ choose a message $m_\sigma$ with symbol $j$ equal to one whose encoding vanishes on $\sigma$. The [linear separation step][linear] works over both fields. Form $\sum_\sigma \xi_\sigma m_\sigma$ with independent coefficients uniform on $t$ integers and replace $Z$ by zeros.

For fixed coins and other coefficients, if the tree stays in $\sigma\cup Z$, varying $\xi_\sigma$ leaves the entire path unchanged while the right answer takes $t$ distinct values. Summing over the finite collection of possible surviving query sets gives success at most their number divided by $t$. Lean [averages only finitely many measurable witness events][average], so no joint measurability in the message is needed. Taking $t$ large contradicts the common lower bound. This [recovers the row span after every allowed erasure][span], hence [disjoint matchings][match] and the [stated length bound][length]. The proof [in the paper][paperproof] uses the same finite argument.

## A direct test at exactly half the positions

Over either field encode $k\ge2$ coefficients of a polynomial of degree below $k$ by its evaluations at $1,\ldots,2k$. Set $\rho=1/2$. Keep any $k$ evaluations and zero the rest. There are at most $k$ changes. The retained values can be specified independently. The constant coefficient is a linear combination of them with every weight nonzero, by interpolation at zero.

Choose the retained values independently from $t$ equally likely numbers. Even if told the retained positions, a tree using $q<k$ queries leaves at least one independent value unread at each leaf. Its average chance of recovering the constant coefficient is at most $1/t$. Thus these codes fail the actual definition at every such $q$. At $k=16,q=2$ the numerical hypothesis $\rho k=4q$ holds exactly. For binary values on the first sixteen positions the optimal average success is $1/128$.

[The checker](trees.py) optimizes over adaptive trees by counting possible constant coefficients after each query. For each possible next query the earlier replies translate the answer by a known amount, so each child has the same optimal count. Run <code>python3 trees.py</code> to reproduce [the log](trees.log).

## What changes if the probability depends on the input?

Keep the decoder fixed and require a measurable set of successful tapes of positive mass for each input, with no common lower bound. For each of the evaluation codes above, **one-query recovery under this weaker condition is equivalent to the continuum hypothesis** $|\mathbb R|=|\mathbb C|=\aleph_1$, assuming choice. Such decoders also fit a two-query budget. At every $k\ge16$ the numerical hypotheses of Theorem 1.2 then hold, yet the length stays $2k$.

* **Sufficiency.** Well-order the field with countable initial segments. Sample a uniform position and read $y$. Enumerate the countable collection of assignments of values at or below $y$ in that order to any $k$ distinct positions. Pick an assignment by a positive-mass distribution on the enumeration, interpolate and return the requested coefficient. At least $k$ positions are clean. With positive probability the sampled position is a largest clean value in the chosen order, and then some enumerated assignment is correct. Coins can be a position and a natural number with masses $2^{-r-1}$ for $r\ge0$, independently drawn. Every fixed-input success event is measurable on this discrete space. The arbitrary branch functions allowed by the model are essential.
* **Necessity.** Let just two retained evaluations $u,v$ vary, all others zero. The answer is $au+bv$ with $ab\ne0$. Split tapes into those querying $u$ and all others. Each part has a measurable superset of minimum mass by intersecting a sequence approaching the infimum. For fixed $u$, the positive measurable success certificates for different $v$ intersect only outside the first part. Within its measurable superset their pairwise intersections are null, since any measurable subset missing the part can be removed. Hence only countably many $v$ give positive mass there. For fixed $v$ the other superset similarly allows only countably many $u$. Together these cases cover every pair. Take $\aleph_1$ choices of $u$. If the field were larger, some $v$ would miss all their first-case countable sets, contradicting the second case.

For **jointly measurable** decoders the weaker condition still implies the original span criterion. In the paper's construction use independent continuous uniform coefficients on $[0,1]$. Assume for each $\sigma$ that staying in $\sigma\cup Z$ and answering correctly is jointly measurable in coefficients and coins, as for Borel query and output rules. Every section in $\xi_\sigma$ has at most one point. Fubini and the finite union over $\sigma$ give zero average success, impossible for a measurable success probability positive everywhere. The [converse from the span criterion][converse] restores a uniform bound.

The alternative quantifiers and the finite example are independent checks. The upstream result needs no additional regularity or set-theoretic assumption. This pass did not rebuild Lean.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/intro.tex#L11-L27
[decoder]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Definitions.lean#L20-L49
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Statements.lean#L15-L33
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Cryptography/Definitions/Queries.lean#L16-L40
[event]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L51-L55
[prune]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Sanity.lean#L169-L177
[linear]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L41-L47
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L64-L77
[span]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L79-L123
[match]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L129-L145
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L134-L164
[paperproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/codes.tex#L28-L40
[converse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L149-L174
