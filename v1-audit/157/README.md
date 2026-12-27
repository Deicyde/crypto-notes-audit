# Note 157 — Does the oracle really construct the matrices?

**Verdict.** The deterministic construction survives the check. In particular, a table called “advice” in the proof does not give the algorithm free information at each input length. An independent count of changed entries yields stronger guarantees for the matrices used in both Lean proofs. These are mathematical deductions from the intermediate results, with finite checks below.

## One algorithm across all lengths

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/tex/intro.tex#L15-L21) fixes the field first. The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Statements.lean#L14-L18) also fixes its encoding before choosing one matrix family. [Constructibility](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Definitions.lean#L25-L41) requires a single [NP language](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Classes.lean#L57-L70) and a single algorithm for the whole family. The rigidity condition alone is eventual. Neither claim requires one machine uniform over varying fields.

Could an oracle answer or field encoding conceal the output? The [oracle interface](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Oracle.lean#L17-L54) supplies one Boolean per query. The number of rounds is printed in unary by a [polynomial-time machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L26), and [a step prints at most one bit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/TuringMachine.lean#L54-L73). A transcript of $r$ answers takes at most $4r+1$ bits. Thus running the query machine on each successive prefix and then the output machine takes polynomial time. The [input code](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L96-L124) for $n$ is `(10)ⁿ0`, linearly interchangeable with $1^n$. The [tree](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L25-L36) and [matrix table](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L176-L182) rules give the exact output length

$$
(n+1)^3+2n+2+\sum_{i,j}\operatorname{codeLength}(M_{ij}).
$$

The field is finite, so the last sum is $O(n^2)$ even for an arbitrary fixed naming convention. The [SAT specialization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Sanity.lean#L96-L105) works for both algorithms.

## The two places a search could fail

* **A different table might pass verification.** The oracle [searches for valid advice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Halving.lean#L102-L120). A [valid encoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Halving.lean#L27-L45) has a bounded table witnessing it. The [uniqueness proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Halving/Advice.lean#L91-L105) first transfers the tag for the number of places, then all entries. Only the first table needs a size bound. Even a second decoding with an initially unrestricted size must agree.
* **Finding a maximum might require exponentially many trials.** The actual [binary search](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Prover/BinarySearch.lean#L96-L109) asks whether *some* feasible value lies between the trial threshold and the upper bound. It guesses a polynomial-length binary witness. This works even with gaps. For example, if only 3 is feasible among 0 through 15, testing membership at 8, 4, 2 and 1 would miss it. The threshold test succeeds at 2 and then 3. The [chain argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Chain.lean#L143-L165) separately uses predecessor closure to justify extending the last link. [Empty searches are guarded](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Prover/Witnessing.lean#L82-L90). The [returned list](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Prover/Witnessing.lean#L18-L20) contains only qualifying matrices and can be empty only if the residual proposition holds. For sufficiently large $\nu$ divisible by 33 that proposition $\nu_0\le\nu\Rightarrow 33\nmid\nu$ is false, so the [default empty matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Prover.lean#L24-L46) cannot be selected in the first construction.

## A sharper way to count changes

The [upstream argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Decomposition/Rigidity.lean#L43-L70) counts crowded rows and columns separately. Suppose $M$ has no [$(R,s)$-decomposition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Decomposition/Sparse.lean#L18-L28), with integer parameters. For every integer $0\le q\le R$,

$$
\operatorname{rig}_M(q)\ \ge\ (R-q+1)(s+1).
$$

Indeed, take any rank-at-most-$q$ matrix $L$. While a row or column of $M-L$ has more than $s$ nonzeros, remove its remaining entries as one rank-at-most-one matrix. Each removal consumes at least $s+1$ distinct changes. If there were at most $R-q$ removals, adding them to $L$ would leave a remainder with at most $s$ nonzeros per row and column, giving the forbidden decomposition.

This inequality can be exact. In order at least $(R+1)(s+1)$, use $R+1$ rows with disjoint supports of $s+1$ ones, all other rows zero. A combination of $h$ of those rows with nonzero coefficients has $h(s+1)$ nonzero positions, so changing at most $s$ positions per row cannot cancel it. Zeroing $R-q+1$ rows attains the bound. This example concerns the general inequality only.

### Theorem 1.1

For the [family in the proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Main.lean#L32-L52), let $c>0$ be its fixed integer and $N$ the largest power of $2^{33}$ at most $n$. The [unpadded corner](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Output.lean#L21-L50) has no decomposition with $R=\lfloor N/(2c)\rfloor$ and $s=\lfloor N^{1/33}/2\rfloor$ for all sufficiently large $n$. [Restricting changes to the corner](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Output.lean#L72-L76) cannot increase rank or cost.

Take $q=\lfloor n/(2^{35}c)\rfloor$. Since $n<2^{33}N$, we have $R-q+1>N/(4c)$ and $s+1>N^{1/33}/2$. Thus

$$
\operatorname{rig}_{M_n}\big(n/(2^{35}c)\big)>\frac{n^{34/33}}{2^{37}c}.
$$

The exponent margin over $1.03$ is $1/3300$. The displayed bound therefore suffices when $n\ge(2^{37}c)^{3300}$ **and** the earlier construction applies. This does not compute $c$ or its starting order. The [circuit corollary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Main.lean#L54-L60) uses the same family.

### Theorem 1.3

The [prime-field algorithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/AlmostLinear.lean#L110-L126) chooses its output order $n$. For every sufficiently large input order $n_0$ in that proof, set $\nu=\lfloor\log_2 n_0\rfloor\ge10000$, $L=\log_2 n$ and use the [formal parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/AlmostLinear/Descriptions.lean#L21-L28) $\kappa\le4\sqrt\nu+4$ and $\sigma=\lfloor(\nu-\kappa)/2\rfloor$. The [actual certificate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/AlmostLinear/Verifiable.lean#L19-L21) gives $\sigma<L\le\nu$, $R=\lfloor n/2^\kappa\rfloor$ and $s=2^\sigma$. This differs from the [paper’s intermediate choice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/tex/integers.tex#L94-L96).

At $q=\lfloor n/2^{\kappa+1}\rfloor$ the count gives more than $n\,2^{\sigma-\kappa-1}$ changes. Here $\sigma\ge0.47\nu$ and $\kappa+1\le4.05\sqrt\nu<6\sqrt L$. The loss $(L/2+\kappa+1-\sigma)/\sqrt L$ increases with $L$ because $\sigma>\kappa+1$. At $L=\nu$ it is at most $(3\kappa/2+1.5)/\sqrt\nu\le6.075$. Thus the [stated order interval](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/AlmostLinear/Output.lean#L44-L74) is preserved and the [constants 8 and 11](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/tex/intro.tex#L27-L30) can be replaced, for these witnesses, by **6 and 6.1** respectively.

$$
\operatorname{rig}_M\!\left(\frac{n}{2^{6\sqrt{\log_2 n}}}\right)
> \frac{n^{3/2}}{2^{6.1\sqrt{\log_2 n}}}.
$$

## Reproduction

Run `python3 -B check.py | diff -u check.log -` with Python 3.10 or later. The [checker](check.py) exhausts all four-bit witness predicates, computes exact edit distances by breadth-first search on binary matrices, and tests encoding lengths and rounding. The [log](check.log) includes 113,077 comparisons for order four at $s=1$, with 3,072 equalities. The tests do not extract the oracle machine or rebuild Lean.
