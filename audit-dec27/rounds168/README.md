# Note 168 · Why the fourth round matters

**For every strategy using at most three classical rounds, one rule predicts all its missing tests with high probability, even at the full published query budget. In four rounds, polynomially many questions can make that prediction fail with probability tending to one.** The threshold is for reconstructing the Lean answers from the printed answers at the same addresses. The [previous four-round test][four] rules out **every** classical reconstruction rule in that setting.

There is also a comparison in the [quantum query model][model]. Encode the printed information in the same format as Lean, guessing just the final test as described below. Both choices give valid completely unimodal objective functions on the same random cube. Three quantum rounds have vanishing distinguishing advantage between these two distributions. Four classical rounds distinguish them with advantage tending to one.

This refines [finding 97][prior]. **The lower bound on finding the sink survives.** [Theorem 1.3][paper] and [its formal statement][formal] ask for [hard distributions][quantifiers]. The [formal proof][main] handles the real Lean answers [directly][resist]. It never requires the printed answers to predict the additional test.

## Which two oracles?

Use the [joint construction][joint] and either set of [paper parameters][params]. Each vertex has an outmap specifying which edges go out. The [printed objective][print] reveals that outmap and the [history of completed or refused writes and block tests][run]. The [Lean script][script] also tests the final write on completion. Its [value][value] ranks the test list, with the outmap encoded in the low n bits.

Let **T** give Lean’s answer. Let **G** use the identical format but replace the last test of a completed terminal write with **heavy unless the written set is empty**. In case of refusal there is no test to guess. The [public control rules][run] determine whether the write is terminal and whether its set is empty. The set sizes are known even when membership is hidden. Both answers determine the printed answer. Conversely the printed answer determines G. These are classical conversions. The raw printed integer has a different encoding. We make no assumption about computing these conversions with a single coherent XOR query.

G is itself a legal [`findMinimum` input][minimum]. A refusal ends the list earlier than a completion. At an ordinary test, the printed bit is the complement of the Lean bit. These two cases reverse the order of distinct printed histories, including when the first difference is at the final write. Equal printed histories give equal guessed lists and equal targets on the same instance. Thus equal guessed ranks and outmaps force identical vertices. Along an [outgoing edge][edge] either the high rank decreases or the history stays the same and one outgoing bit disappears. This also handles edges in the padded coordinates. Replacing one bit preserves the length bound, so the [numeric bound and low-bit argument][numeric] give values below $4^n$. The two oracles induce the same orientation and have the same unique minimizer.

## A three-round estimate

Let $m=4Ph16^L$ be the active dimension, with $L,P,h\ge1$, and $k=m/(16h)$. Following the first decoy at each level leads to a level-one instance with k ordered blocks of $16h$ coordinates. Write Y for its first string and B for its level-zero decoy string. Inactive coordinates simply point toward zero.

Define

$$
A=(L-1)m e^{-h/4},\quad p_*=k e^{-h/8},
$$
$$
\delta_1=A+k e^{-9h/8},\qquad
\delta_2=A+k e^{-49h/8},\qquad
\delta_3=A+k e^{-49h/8}+k(27/32)^h,\qquad
\eta=p_*+Q\max_i\delta_i .
$$

For any randomized strategy with at most $Q$ queries in at most three rounds, the probability that T and G differ at any queried address is at most $\eta$ when the two executions share an instance and coins. This includes strategies using only printed answers, or the actual Lean answers. Queries in a round must be fixed before that round's answers. The strategy has no advance instance information.

Use an ideal execution. The first two batches get the following predictions, prepended with the known history of all-heavy ancestors. Clip the ideal algorithm to its query and round limits on unexpected transcripts. **Do not condition later batches on earlier predictions being correct.**

1. **First round.** Predict all blocks heavy, the base write completed, target B and terminal heavy. This response depends on B alone apart from the address. For a fixed query v each block has a binomial count with mean $4h$ of positions where $Y=B\ne v$. These survive the base write. The probability of fewer than h is at most $e^{-9h/8}$ by the lower-tail bound. If every block has enough, all predictions hold in the standalone level-one run.
2. **Second round.** Conditional on B the addresses are fixed and Y is fresh. Predict all initial blocks heavy. A specified block is light with probability at most $e^{-49h/8}$ by Hoeffding. Now predict completion of the base write exactly when each block has at least h positions where $Y=B\ne v$. On the all-heavy branch this is precisely the [remaining-witness test][guard]. Completion gives target B and a heavy final test. Refusal gives Y and no final test. The response needs only B, Y and the placement of the positions where they agree.
3. **Third round.** Use G itself as the ideal answer. The addresses now depend at most on the information just listed. Reveal also the location in the ordered partition of every coordinate outside $E=\{i:Y_i=1,\ B_i=0\}$. Model the partition by a uniform ordering cut into equal blocks. Even with these revelations, the E coordinates are assigned uniformly to the remaining slots. Each block initially had a binomial number of E slots of mean $4h$. The probability that any has fewer than $3h$ is at most $p_*$ by the lower-tail bound. Pay this cost **once**.

Fix a third-round address and choose the less frequent query bit on E, breaking ties arbitrarily. In each block consider its first $3h$ E slots. If the number H carrying this less frequent bit reaches $2h$, call this a bad sample. Sampling without replacement gives

$$
\mathbb E[2^H]\le(3/2)^{3h},\qquad
\Pr[H\ge2h]\le(27/32)^h .
$$

Indeed, expand the product of one plus the indicator at each sampled position. Any $a$ specified positions are all marked with probability at most $2^{-a}$. Sum over subsets and use Markov’s inequality. [`sparse_tail`](Third.lean) checks the bound directly as an integer inequality on ordered draws.

If no block has a bad sample, two cases cover the first phase.

* If ones were less frequent, every block has at least h zeros of v where Y is one. All blocks are heavy.
* If zeros were less frequent, every block has at least h ones of v. A first light block that immediately triggers the cutoff leaves either an empty set or at least one full block. The terminal zero write has exactly the predicted test in both cases.

If instead the first light block starts a second phase, its string and partition are fresh. Except with probability $k e^{-49h/8}$ all its blocks are heavy. A base write after any all-heavy phase is either refused or keeps at least h disagreements and therefore tests heavy.

**Returning to the root.** Every good standalone run above has at least $kh/4$ [persistent coordinates][persistent], meaning that every completed write to such a coordinate disagrees with the query. An all-heavy first phase keeps h per block. An immediate cutoff has at least $k/2-1\ge k/4$ preceding heavy blocks that stay untouched. A second all-heavy phase covers more than half the blocks. At each parent the block count is divided by 16. Thus the child supplies at least four times h times the parent block count in total. The [spread and copying lemmas][copy] give the correct prefixed histories and targets, preserving the terminal test, except for at most $m e^{-h/4}$ per ancestor. They leave at least h persistent coordinates per parent block. All parent secrets are independent of the information used to choose the ideal queries. This gives A. Summing the conditional error bounds for the ideal batches gives $\eta$. Until the first discrepancy the actual executions have the same addresses.

## Quantum comparison and the fourth round

Use the [fixed batch sizes][quantum] $q_i$ of the quantum algorithm. Use the same three ideal answer functions as XOR oracles in the respective rounds. Before each ideal round the state depends only on the data already exposed. For either real oracle, condition on these data and project onto the basis tuples containing a query where that oracle differs from the ideal one. Each tuple has conditional error probability at most $q_i\delta_i$ outside the exceptional count event in round three. On that event the projected squared norm is at most one. Hence its expectation is at most $a_i=q_i\delta_i+\mathbf1_{i=3}p_*$.

The [hybrid argument][hybrid] bounds the root mean square distance from each real final state to the ideal one by $2\sum_i\sqrt{a_i}$. Keep the square root of the batch size here. The distance between real final states is at most $4\sqrt{3\eta}$ by Cauchy–Schwarz. For any fixed measurement event the absolute difference of average probabilities is at most twice that. This compares oracles with identical registers. It does not require observing a quantum query transcript.

For either published choice of $Q$, $h\ge4\ln(n^3(2Q+1)^2)$ and Q grows faster than any polynomial. Since $(27/32)^h\le e^{-5h/32}$, even $Qk(27/32)^h\le Qk\,n^{-15/8}(2Q+1)^{-5/4}$. All terms in $\eta$ vanish faster than any inverse polynomial.

In four rounds, run the [batch strategy][four] on the printed information decoded from the answers. Check whether any answer differs from its reconstruction by G. This never happens under G. Under T it happens with probability tending to one by the [paired-slot argument][adaptive]. The $n^2+m+2$ calls fit both budgets eventually. This is an information difference under an explicit coupling and recoding. It does not give a faster way to find the sink.

**Checks on the four-round argument.** At the first level-one phase the [trial masks][four] use only coordinates in E. The paired swaps move only zeros of Y. Before the midpoint both swapped slots remain in the same untouched remainder after a pass. At or past the midpoint the finish writes zeros, so neither the target nor the printed history changes. Take the swap count before paying for any ancestor-copy failure. For the two required marker blocks, a typical eligible count is $4h+O(\sqrt h (\ln n)^{1/4})$. The relative entropy exponent for exactly $h-1$ inclusions has leading coefficient $4(3/8)^2/(2(1/4)(3/4))=3/2$ in front of $\ln n$. Even retaining the local factor $h^{-1/2}$ leaves success probability at least $n^{-3/2-\gamma/2+o(1)}$ per independent trial on typical data, with $\gamma=0$ for the query parameters. This is enough for $n^2$ trials at every fixed $\gamma<1$. Conditioning first on earlier successful copying or assuming every trial independently redraws the eligible sets would need a different argument.

## Replay and limits

From this folder, run `sh replay.sh /path/to/crypto-notes` with a clean upstream checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. The [runner](replay.sh) checks 20 axiom reports under Lean 4.34.1 with warnings as errors against [expected.log](expected.log).

* [Third.lean](Third.lean) checks sampling without replacement, the surviving-witness count and the implication for nonempty cutoff tails on lists of positions.
* [The extractor](extract.py) takes the original [position function and comparison lemmas][position] and supplies the Boolean order fact by cases. [History.lean.in](History.lean.in) checks the equality and order claims for public control trees, including arbitrary refusal and final-write branches.

The mapping of the actual runs to that tree, the law and conditioning arguments, concentration estimates, quantum hybrid and application of the four-round strategy are written deductions. These checks use the standard library and do not rebuild the whole upstream project.

[prior]: ../../v1-audit/168/README.md
[four]: ../../v1-audit/168/Batches.md
[adaptive]: ../../v1-audit/168/Adaptive.md
[joint]: ../joint168/README.md
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L15-L40
[quantifiers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L26-L35
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Main.lean#L49-L58
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L9-L16
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L50-L61
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L32-L57
[script]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L78-L96
[guard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction/Runs.lean#L33-L45
[value]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean#L202-L225
[minimum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L75-L87
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/sinks.tex#L44-L49
[numeric]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean#L217-L250
[position]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean#L168-L200
[persistent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L7-L35
[copy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L39-L69
[quantum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L125-L155
[hybrid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L29-L39
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L76-L83
[resist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L44-L67
[print]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L62-L72
