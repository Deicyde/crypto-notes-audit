# Note 221 · The second implication in Corollary 8.1

**Partial review.** We checked the independent statement about two complexity classes in [Corollary 8.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000221-quantum-oracle-polynomial-speedup/tex/bqp.tex#L7-L14). This review covers the second implication alone. It does not cover the paper’s main theorem or the first implication.

Suppose a promise problem belongs to PromiseBQP but lies outside PromiseBPP. [The formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000221-quantum-oracle-polynomial-speedup/lean/QuantumOracleQueries/Statements/PartII.lean#L98-L100) says the separation persists with probability one after adding a random oracle. Two details matter. The classical machine may depend on the oracle, and an intermediate error bound exceeds one third.

The [final argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000221-quantum-oracle-polynomial-speedup/lean/QuantumOracleQueries/RandomOracle.lean#L67-L73) fixes one separating problem before taking the probability-one event. A [quantum machine can ignore the oracle](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000221-quantum-oracle-polynomial-speedup/lean/QuantumOracleQueries/RandomOracle/Machines.lean#L51-L53). For each fixed classical machine the [averaging argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000221-quantum-oracle-polynomial-speedup/lean/QuantumOracleQueries/RandomOracle/SampledOracle.lean#L90-L104) gives a probability-one failure event. The [countability proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000221-quantum-oracle-polynomial-speedup/lean/QuantumOracleQueries/RandomOracle/Machines.lean#L57-L71) allows their intersection before a putative machine is chosen. Thus even a different choice at each oracle is covered. There is no need to intersect over all promise problems.

The paper gives average error at most $0.9/3+0.1=2/5$. The [Lean estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000221-quantum-oracle-polynomial-speedup/lean/QuantumOracleQueries/RandomOracle/SampledOracle.lean#L77-L88) uses the looser $1/3+1/10\le4/9$. Both bounds leave a constant gap below one half. [`AcceptsWithCoins.inBP`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000221-quantum-oracle-polynomial-speedup/lean/QuantumOracleQueries/RandomOracle/BoundedError.lean#L89-L101) explicitly invokes that gap. To check its size independently, for odd $t$ and error at most $p$, the error of an independent majority vote is bounded by

$$
\sum_{j>t/2}\binom tj p^j(1-p)^{t-j}.
$$

The first odd $t$ for which this upper bound falls below one third is 5 at $p=2/5$ and 15 at $p=4/9$. Either is a constant. The change therefore preserves the second implication.

Run `python3 check.py` here for the [rational arithmetic](check.py) and [log](check.log). This is a written argument and source comparison with no new Lean build.
