# Note 81 · Error accounting for the honest parties

**Partial review of Theorem 3.3(b).** The printed and formal calculations use different intermediate estimates. Both support the same upper bound on the probability that the honest parties fail to agree.

The [paper’s equation (5.2)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000081-quantum-secure-merkle-puzzles/tex/proof.tex#L44-L52) allows $2m/|\Sigma|$ in the single-call estimate. [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000081-quantum-secure-merkle-puzzles/lean/QuantumMerkle/Security/Correctness.lean#L16-L27) allows $km/|\Sigma|$, a factor of $k/2$ more. At $\ell=12$, [the definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000081-quantum-secure-merkle-puzzles/lean/QuantumMerkle/Definitions/Construction.lean#L18-L28) give $m=4096$, $d=5$ and $k=32$, so this factor is already 16.

The [final summation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000081-quantum-secure-merkle-puzzles/lean/QuantumMerkle/Security/Correctness.lean#L51-L79) counts $k$ calls on one side and one on the other by a union bound. Independence between calls is unnecessary. Using the [leaf bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000081-quantum-secure-merkle-puzzles/lean/QuantumMerkle/Parameters.lean#L42-L44) and the [alphabet bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000081-quantum-secure-merkle-puzzles/lean/QuantumMerkle/Parameters.lean#L96-L98), the excess over the [target](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000081-quantum-secure-merkle-puzzles/lean/QuantumMerkle/Statements.lean#L62-L67) satisfies

$$
(k+1)\left(\frac{2(k-1)}m+\frac{km}{|\Sigma|}\right)-\frac{2k^2}m
\le \frac{k(k+1)/m-2}{m}\le0.
$$

The last step uses $k+1\le2k$ and $k^2\le m$. Thus even the larger allowance fits. The proof of the error claim then uses agreement on runs in which no call aborts.

Run `python3 check.py` here for the [rational comparison](check.py) at 245 lengths and its [log](check.log). We checked the summation and the final correctness implication in source. We did not repeat the probability analysis of an individual call, rebuild Lean or assess security.
