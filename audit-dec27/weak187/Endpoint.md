# Constant success at the quadratic endpoint

For the uniform triangle search in [Theorem 3.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L67-L79), let T be the expected number of input probes on the uniform graph and the machine’s coins. For n ≥ 2²⁴, its success probability satisfies

> p ≤ 8T/(n² log₂ n) + 1/n² + ½ n^(−1/4).

Consequently constant success requires Ω(n² log n) expected probes. A RAM running in n² steps has p = O(1/log n). This leaves room for the [weak success requirement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L96-L105), which allows success tending to zero.

There are [3n² independent edge labels](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L20-L29) of order M = n³. Each takes D = ⌈log₂ M⌉ [one-bit cells](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L35-L78). Tags, padding, header, length and word width are fixed at a given n. Each [input instruction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L69-L89) reads one cell. The [output](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L89-L100) names at most one triangle, with [unambiguous decoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Sanity/Faithful.lean#L79-L83).

Put k = ⌊(log₂ n)/24⌋ and d = k+1. Mark an edge if its dth probe is reached or the output uses it. For one edge, freeze all other labels and the tape. Suppress every step except probes of this label, returning true just before its dth probe or otherwise testing output membership at halt. This gives a Boolean test f of depth at most k on the D bits, including repeated queries. Complete impossible transcripts arbitrarily. For each third vertex the required label is the negative sum of the other two edges. These n targets are independent uniform residues because distinct third vertices use disjoint pairs of edges.

Write H for their empirical mean and U for uniform mean on one label. By the [adaptive test estimate](../probes187/README.md#a-test-chosen-after-seeing-every-other-entry),

> E H(f) ≤ E U(f) + ½√((B−1)/n), where B = ∑ᵣ₌₀ᵏ binom(D,r).

In brief, these tests lie in the fixed span of degree ≤ k monomials restricted to valid labels. In an orthonormal basis starting with 1, the expected squared length of the nonconstant empirical means is at most (B−1)/n. Apply Cauchy–Schwarz to the coefficients of 2f−1, of squared norm one, even though f depends on the targets. Here D ≤ 72(k+1) ≤ 144k. The binomial expansion gives B ≤ 32ᵏ(33/32)^D ≤ 2^(12k) ≤ √n.

Conditional on the other labels and tape, at most n H(f) of the M possible labels allow a successful output using this edge. Repeated targets only increase that bound. Sum over all edges. Each success counts three times, and the expected number of marks is at most T/d + 3. Therefore

> 3p ≤ (n/M) · (T/d + 3 + 3n² · ½ n^(−1/4)).

This gives the displayed bound since d > (log₂ n)/24. The circuit input count alone exceeds n² at large n.

[Triangle.lean](Triangle.lean) checks the marked target count, the per-run probe charge and the dimension estimate by Pascal recursion. The reduction from the RAM to tests, independence, expectation calculation and logarithm comparisons are written arguments. [The earlier checks](../probes187/README.md#reproduction-and-limits) cover test truncation, span and moment inequalities.
