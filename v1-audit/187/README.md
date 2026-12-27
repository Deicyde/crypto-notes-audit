# Note 187 · Exact linear time cannot meet the formal 3SUM premise

**Verdict.** The [earlier audit][prior] showed the circuit premise of [Theorem 1.1][main] is impossible at $\varepsilon=1$. For different reasons the same holds for the formal random-access machine (RAM). An algorithm that finds a zero triple with any fixed positive probability must inspect $\Omega(n\log n)$ **input bits**, even with unrestricted computation between inspections. This is a statement about [the formal input layout][cost]. This proof gives no linear-time obstruction on machines that read a whole integer in one step. The authors [explicitly acknowledge the one-bit convention][scope]. Below I also check 3XOR and the planted decision problem.

The conclusion for every $\varepsilon'<\varepsilon/6$ survives. [Finding 17][finding] concerns an isolated successful length. [The actual main proof][proof] assumes success at every sufficiently large length, which [passes through the cutoff][cutoff] since $\lfloor N^{1/3}\rfloor\to\infty$. The conversion to residues [only needs integer zeros to remain zeros][modulo]. The [separate question of a single efficient oracle procedure][scope] remains.

## Why adaptively reading part of each integer cannot suffice

The [source task][task] draws $n$ independent integers uniformly from $[-n^3,n^3]$. The solver [reports one triple or gives up][output], and the [indices must be distinct][indices]. The upstream [reading bound][entry] counts inspected entries. That alone permits inspecting one bit of every entry in linear time. The [instruction semantics and fixed word width][reads] allow us to count individual bits instead. Fix all coins. Each step can inspect at most one input bit beyond the public length.

Let $M=2n^3+1$, $K=\binom{n-1}{2}$, $D=\lfloor\log_2(2n^3)\rfloor+1$ bits per entry and $1\le d\le D$. For any algorithm using at most $T$ probes, I obtain

$$
\Pr[\text{success}]
\le \frac{nK}{3M}\left(\frac{T}{nd}+\frac3n+
2\sqrt{\frac{4^d\binom Dd}{n-1}}\right).
$$

**Selection.** Mark index $i$ if it receives at least $d$ probes or appears in the output. At most $T/d+3$ indices are marked per run. Fix every entry except $X_i$. The set $S$ of values of $X_i$ that mark $i$ is decided by at most $d$ bit tests. Simulate until the $d$th probe there, or stop at the output if earlier. After the stopping rule is fixed, remove repeated tests and refine short branches with unused bits. Thus $S$ is a disjoint union of at most $2^d$ cells, each fixing exactly $d$ bits of the shifted integer $X_i+n^3$. Cells are intersected with the valid range.

**Dependence.** The algorithm can tailor $S$ to all the other entries. To handle this, for each fixed cell $C$ let $H(C)$ be the fraction of the $K$ unordered pairs outside $i$ with $-X_j-X_k\in C$. Its fixed-set mean $m(C)$ is at most $|C|/M$ by fixing one summand. Disjoint pairs are independent. Each pair intersects at most $2n-5$ pairs including itself, so $\operatorname{Var}H(C)\le(2n-5)/K\le4/(n-1)$.

For the selected union, Cauchy–Schwarz bounds $(H(S)-m(S))^2$ by $2^d$ times the sum of $(H(C)-m(C))^2$ over **all** $2^d\binom Dd$ cells. Here $m(S)$ evaluates the fixed-set mean at the chosen set. Taking expectations then gives

$$
\mathbb E H(S)\le \Pr[i\text{ marked}]+2\sqrt{4^d\binom Dd/(n-1)}.
$$

**Counting.** Conditional on the other entries, at most $K H(S)$ possible values of $X_i$ both mark $i$ and complete any zero triple through it. Divide by $M$, sum over $i$ and use the mark budget. Every successful run contributes at least three indices. Averaging over coins gives the displayed bound.

## Consequence and checks

Take $d=\lfloor\log_2 n/16\rfloor$ for $n\ge2^{16}$. Since $D\le4\log_2 n$ and $(65/64)^{32}<2$, the binomial expansion gives

$$
4^d\binom Dd \le 256^d(65/64)^D\le n^{5/8}.
$$

The discrepancy term is at most $3n^{-3/16}$ and $nK/(3M)<1/12$. Thus $T=O(n)$ gives vanishing success. At $T=n$ even the [overview's one-in-a-thousand example][overview] becomes impossible by $n=2^{1344}$. This conservative threshold illustrates the limit, with no practical performance claim.

The [formal solver premise][solver] at $\varepsilon=1$ is therefore empty for both cost models. A solver costing $n^{1+o(1)}$ with constant success in the formal model still gives every requested saving $\varepsilon'<1/6$. Apply the theorem with $\varepsilon=1-\delta$ where $0<\delta<\min(1,1-6\varepsilon')$. The bit bound does not imply that the infimum exponent exceeds one.

Run <code>python3 probes.py</code> and compare [the log](probes.log). The [checker](probes.py) examines every depth-two selection set for the true range at $n=3$ and a small overlapping-pair example at $n=5$, $W=4$. It also checks the numerical estimates with integers and fractions. The general proof above is an independent mathematical argument. No Lean rebuild or formalization was performed in this pass.

## Does the endpoint survive for the two other problems?

The [3XOR and planted decision statements][variants] have the same obstruction, including on the RAM. Here the inputs are uniform group elements of $D=\rho\lfloor\log_2 n\rfloor$ bits each, with $\rho=3$ for 3XOR and fixed integer $\rho\ge3$ for decision. The [encoding][cost] uses exactly these bits. The circuit input count alone again suffices. For the RAM the following argument rules out even $o(n\log n)$ probes.

For a fixed cell $C$, each pair target is uniform in the group. Two distinct pairs give independent targets even when they share an entry, by conditioning on that entry. Thus $m(C)=|C|/2^D$ and $\operatorname{Var}H(C)\le m(C)/K$. For each choice of $d$ positions the means of its cells sum to one. The same Cauchy–Schwarz step therefore gives a sharper error bound for any selected depth-$d$ set $S$,

$$
\mathbb E\left|H(S)-|S|/2^D\right|\le e_d=\sqrt{2^d\binom Dd/K}.
$$

**3XOR.** Use the selection and counting argument with this error and $M=2^D\ge n^3/8$. The prefactor $nK/(3M)$ is at most $4/3$.

**Planted decision.** The [specified distribution][plant] first selects a uniform triple and conditions a uniform list on its sum being zero. Equivalently choose a uniform position $i$, an unordered pair $j,k$ uniformly outside it, and independent uniform entries except at $i$. Set $X_i=-X_j-X_k$. Each triple has exactly three choices of the distinguished position, and each assignment to the other entries has exactly one completion.

Let $A$ be any acceptance event computed by the algorithm and $B_i$ the event that position $i$ receives at least $d$ probes. Test $A\cup B_i$ by stopping with success immediately at probe $d$ there. Conditional on the other entries and the coins this is a depth-$d$ set $S$ independent of the hidden pair. Its probability is $H(S)$ under planting at $i$ and $|S|/2^D$ under uniform input. Average over $i$. On uniform input $i$ is independent of the run, so $\Pr_U(B_i)\le T/(nd)$. Hence

$$
\Pr_P(A)\le\Pr_P(A\cup B_i)\le\Pr_U(A)+T/(nd)+e_d.
$$

Applying this to the complementary event also bounds the absolute advantage. The truncation is essential because the number of probes of the planted position need not have the uniform distribution.

In both cases take $d=\lfloor\log_2 n/(32\rho)\rfloor$ for sufficiently large $n$. The binomial expansion at $1/(16\rho)$ gives

$$
2^d\binom Dd\le (32\rho)^d(1+1/(16\rho))^D\le n^{3/8}
$$

since $32\rho\le2^{8\rho}$ and $e^{1/16}<2^{1/8}$. Thus the error tends to zero. With $T=o(n\log n)$ both success for search and advantage for decision vanish. As before, any solver of cost $n^{1+o(1)}$ would still give every strict saving in the respective conclusion, using $1-2\rho\varepsilon'$ in place of $1-6\varepsilon'$ for decision.

[The second checker](groups.py) counts the two sampling laws with multiplicity, checks all pairs of targets for independence and tests the mean maximum discrepancy over every depth-two set on small groups. These are finite checks of the identities, with group sizes chosen for enumeration. Run `python3 -B groups.py` and compare [the results](groups.log).

[variants]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L27-L37
[plant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L87-L124
[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/9fab87e7f0451c105c40e58d0f5c2dda9dfb6bc2/audit-dec27/circuit187/README.md#L34-L48
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/tex/intro.tex#L8-L16
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L35-L79
[finding]: https://github.com/Deicyde/crypto-notes-audit/blob/9fab87e7f0451c105c40e58d0f5c2dda9dfb6bc2/FINDINGS.md#L31
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Introduction.lean#L15-L35
[cutoff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Weakening.lean#L79-L84
[modulo]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Sums/Integers.lean#L16-L30
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/README.md#L62-L76
[task]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L18-L25
[output]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L92-L100
[indices]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L11-L18
[entry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Wedge/MustRead.lean#L106-L131
[reads]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Wedge/Reading.lean#L60-L110
[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/README.md#L5-L7
[solver]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L96-L114
