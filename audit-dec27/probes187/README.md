# Note 187 · Is adaptive reading enough to save the linear endpoint?

**Finding 99 holds.** For the three [introductory statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L18-L38), a constant success probability or distinguishing advantage requires Ω(n log n) input-bit probes. This is true even if only the **expected** number of probes on the uniform input is charged. The formal machine uses a stronger worst-case cost. The proof below uses a different estimate from the [first audit](../../v1-audit/187/README.md) and treats the three input distributions together.

This rules out the solver premise at ε = 1 in the formal model. It neither refutes the implication nor gives a lower bound for a machine allowed to read a complete integer in a step. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/tex/intro.tex#L12-L16) asks for every strict saving below the indicated threshold. Those savings still follow from a solver of cost n^(1+o(1)) in the formal model.

## Does the machine have another way to see the data?

* [Inputs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L35-L59) contain one bit per cell, preceded by n. The [only instruction reading an input value](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L69-L89) looks up one cell. Length, initial memory and [word width](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Wedge/Reading.lean#L83-L110) carry no additional information at fixed n. Fixing the random stream therefore leaves an adaptive bit test, even if all work between probes is free.
* The [time predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L69-L79) requires [halting for every stream and exact equality of output laws](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L38-L47). [Decoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Sanity/Faithful.lean#L18-L24) is injective for [the relevant outputs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Sanity/Faithful.lean#L79-L83). A malformed string cannot stand for several proposed answers. In the circuit case the count of input wires alone exceeds n eventually.
* [Search](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L89-L100) gives up or reports **one** [increasing triple](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L11-L18). Success is unconditional on a uniform list. [Planted decision](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L120-L124) takes the difference of two acceptance probabilities. The selected triple is hidden. No solver sees an index telling it where to look.

## One finite estimate

Use a finite abelian group of order M. Write D for the number of bits in an entry, K = (n−1)(n−2)/2, and T for the expected probe count on a uniform list. Let d ≥ 1 be an integer, B the sum of the binomial coefficients binom(D,r) for 0 ≤ r < d, and e = ½√((B−1)/K). For n ≥ 3 the bounds are

| Experiment | Upper bound |
| --- | --- |
| Output one zero triple | (nK / (3M)) · (T/(nd) + 3/n + e) |
| Distinguish planting from uniform, absolute advantage | T/(nd) + e |

The list entries in 3XOR are uniform bit vectors. For integer search take the residues modulo M = 2n³ + 1, using the [centered representatives](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Sums/Integers.lean#L16-L30). They give **the original input bits**. Residues refer to the signed integers, even though their binary encodings add n³. An exact zero is a modular zero. Any additional solutions caused by wraparound are harmless for an upper bound on success. For the decision experiment use the cyclic group of order 2^(ρ floor(log₂ n)).

### A test chosen after seeing every other entry

Fix position i. For each unordered pair j,k avoiding i form the target −Xⱼ−Xₖ. The K targets are uniform and pairwise independent. For pairs sharing an entry, condition on that entry. The two remaining independent uniform entries still give independent uniform targets with laws independent of the shared value.

Let H be the empirical mean on these K targets and U the uniform mean on one symbol. A Boolean test f can be chosen after seeing the other entries and coins and can adaptively read fewer than d bits of its argument. Its acceptance indicator belongs to a **fixed** subspace of dimension at most B. At a branch on bit x the indicator is the left indicator plus x times the difference between right and left. This produces a polynomial of degree at most d−1. Repetitions of a bit in a monomial can be erased. Restricting to the valid codewords, even when M is not a power of two, can only decrease the dimension.

Choose a basis orthonormal for the uniform mean, beginning with the constant 1. For each remaining basis function u, put zᵤ = H(u). Pairwise independence and centering give E zᵤ² = 1/K. Thus the expected sum of these squared discrepancies is at most (B−1)/K. This calculation uses fixed functions, before the test is chosen.

Expand 2f−1 in the same basis. Its squared norm is one, so the nonconstant coefficients aᵤ have sum of squares at most one. The constant cancels, giving 2(H(f)−U(f)) = Σ aᵤ zᵤ. The coefficients may depend on all the zᵤ. For any t > 0, summing the inequalities (taᵤ−zᵤ)² ≥ 0 and averaging gives

> 4t E[H(f)−U(f)] ≤ t² + (B−1)/K.

Take t = √((B−1)/K) and apply the same argument to the complementary event. This bounds the absolute **mean** difference by e. If B = 1 the difference vanishes. Choosing the sign separately for each realization also bounds the mean absolute difference. The key is that there is no independence assumption about the chosen test.

### Search and decision

For search, mark i when the algorithm is about to read its dth bit there or includes i in its output. After the other entries and coins are fixed, this mark is a test f of depth at most d−1. For a branch inconsistent with every valid symbol, choose an arbitrary leaf. Stop **before** answering that probe. There are at most the run’s probe count divided by d plus three marks. Given the other entries, at most K H(f) values both mark i and complete a zero triple through it, counting duplicates only in the upper bound. Divide by M, sum over i and divide by three, since a successful output has three distinct marked positions. The mean of U(f) over i and the other randomness is at most T/(nd) + 3/n. This proves the first line.

For decision, choose i uniformly and then a uniform pair outside it. Draw all entries except i independently, and set i to that pair’s target. This gives the stated planted law because each triple has three choices for i and each assignment outside i has exactly one completion. For acceptance event A, test A **or** reaching the dth probe at i. Again only d−1 bits of i are needed. Under planting the test has mean H(f) conditional on the other entries and coins. Under uniform input its mean is U(f). The extra acceptance on uniform input costs at most T/(nd) since i is independent of that run. Apply the argument to both A and its complement. No cost bound under the planted distribution was used.

### Return to Theorem 1.1

Fix an integer R ≥ 4 large enough that D ≤ R log₂ n eventually, taking R ≥ ρ for decision. Set d = floor(log₂ n / (4R)). For sufficiently large n the binomial expansion gives

> B ≤ (4R)^d (1 + 1/(4R))^D ≤ n.

Indeed 4R ≤ 2^(2R) and (1 + 1/(4R))^(2R) ≤ exp(1/2) < 2. Thus e = O(1/√n). The search prefactor is bounded, since M is at least n³/8 in both cases. If T = o(n log n), success and advantage tend to zero. Conversely a fixed positive lower bound at every large length forces T = Ω(n log n).

At ε = 1 the [solver predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L96-L105) gives at most n steps or wires. A near-linear solver with fixed positive success would still fit n^(1+δ) for every fixed δ > 0 eventually. For any requested ε′ < 1/6 choose 0 < δ < min(1, 1−6ε′), then invoke the theorem at ε = 1−δ. Use 1−2ρε′ instead of 1−6ε′ for decision. The [three proofs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Introduction.lean#L15-L48) use the solver with slack. This endpoint issue does not settle whether the infimum exponent is one.

## Reproduction and limits

Run from the audit root with Lean 4.34.1 and Python 3.10 or later.

```sh
sh audit-dec27/probes187/replay.sh
```

* [Decision.lean](Decision.lean) checks truncation, its exact effect on acceptance, the support identity for monomials and the span of arbitrary adaptive tests. [Five reports](Decision.log).
* [Moment.lean](Moment.lean) checks the orthogonal sum of squares and the adaptive coefficient inequality for an abstract linear, monotone mean. [Five reports](Moment.log).
* [finite.py](finite.py) constructs the monomial basis by exact orthogonalization. On lists of length five it enumerates all assignments outside i and all adaptive events of depths zero through two, choosing the most discrepant event separately for every assignment. It checks both the expected squared norm and the bound on the best test for two odd orders, cyclic order eight and the three-bit vector group. [Exact results](finite.log).

The bridge from the original programs to bit tests, the finite-group probability argument, choice of orthonormal basis, counting of marks and asymptotic comparison are written proofs. The standalone Lean files do not assert a formal lower bound directly on the upstream RAM. The [earlier native checks](../circuit187/README.md) address the circuit cost and reductions separately.
