# Note 197 · When does Theorem 1.1 first cover a source?

**The entropy range in the formal proof is nonempty, but only at extraordinary lengths.** For the constants selected in that proof, the first power-of-two length $n=2^q$ above its logarithm requirement that permits any entropy at all has exponent

$$
q=80811003119257788366978223488350040140298.
$$

At this length the theorem already admits min-entropy $13n/16$. At half this length even fully uniform inputs miss the threshold. These statements concern the proof’s sufficient conditions. They give no lower bound on what an extractor can achieve.

## Which constants enter the conclusion?

[Theorem 1.1][paper] and [its formal statement][statement] leave the constants existential. The latter chooses one polynomial-time family and requires $\lfloor9k/10\rfloor$ output bits. The [independent product law][def] compares the output and the second input jointly with a fresh uniform output paired with that same input. The [final probability estimate][prob] charges the exceptional second inputs by their probability under the second source.

The [paper][formal] says that Remark 11.6’s size estimates were left out of the formalization. We therefore traced the [formal parameter choices][main] independently. From the [sampler][c0], [voters][c1], [condenser][c2] and [entropy allowance][c3] we get

$$
\begin{aligned}
c_0&=100000,\quad c_1=45,\quad c_2=7c_1(2c_0+3)=63000945,\\
C_2&=24\cdot32\cdot7c_1c_0+6=24192000006,\\
a&=8c_2+2=504007562.
\end{aligned}
$$

The [root estimate][root] chooses $1/c=2a=1008015124$ and $C=2a\max(1,C_2)=24385901885856090744$. This agrees with the [README’s approximations][readme]. In the [negligible-error proof][negligible] the threshold constant becomes $\max(C,2/c)$, equal to $C$ for these witnesses.

The proof chooses an unspecified cutoff to ensure $\log_2 n\ge10^6$ and $n\ge2$, and adds two for the equal-length theorem. We can take $2^{1000000}$ before that addition. The computation below uses this sufficient choice. It does not try to evaluate an opaque existential witness.

## A sharp check of the range

For $n=2^q$ with $q\ge10^6$, the threshold $T=2^{C\sqrt{q\log_2 q}}$ allows an integer $T\le k\le n$ exactly when

$$
\Delta(q)=q-C^2\log_2 q\ge0.
$$

The ratio $q/\log_2 q$ is strictly increasing for $q>e$. At $q=2^{135}$ the test fails and at $q=2^{136}$ it passes. Binary search using rational bounds for the logarithm gives $-0.374438\le\Delta(q-1)\le-0.374437$ and $0.614946\le\Delta(q)\le0.614947$ at the displayed exponent. For each normalized argument $1\le z\le2$, the [calculation](threshold.py) sums 50 terms of $\ln z=2\sum_{j\ge0} t^{2j+1}/(2j+1)$ with $t=(z-1)/(z+1)$. The remaining positive terms sum to at most $2t^{101}/(101(1-t^2))$.

At this first admissible exponent,

$$
0.30 < \log_2(n/T) = \frac{\Delta(q)}{1+\sqrt{1-\Delta(q)/q}} < 0.31.
$$

Thus $4n/5<T<13n/16$. For an actual pair of sources, fix the last $3n/16$ bits of each input at zero and fill the remaining bits independently and uniformly. Each string in either support has probability $2^{-13n/16}$. Both sources qualify, and their output length is positive. The [asymptotic argument][asymptotic] goes further and puts the threshold below every fixed positive power of $n$ eventually. We found no failure of the main conclusion in the threshold or quantifiers.

## Reproduction

Run `python3 -B threshold.py` and compare the [output](threshold.log). The [standalone Lean check](Constants.lean) verifies the integer constants, the coarse bracket and the rational power comparisons. Run `lean +leanprover/lean4:v4.34.1 Constants.lean` to reproduce the [axiom reports](Constants.log). The real-logarithm argument and the comparison with the paper are written checks. We did not rebuild the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/tex/intro.tex#L7-L13
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Statements.lean#L19-L34
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Definitions.lean#L20-L24
[prob]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Extractors.lean#L63-L68
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/tex/formal.tex#L5-L8
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Main.lean#L31-L55
[c0]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Seeded.lean#L61-L66
[c1]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/GoodSeeds.lean#L63-L68
[c2]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Condenser/Parameters.lean#L18-L22
[c3]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Extractors.lean#L36-L37
[root]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Threshold.lean#L71-L99
[readme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/README.md#L42
[negligible]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Main.lean#L73-L86
[asymptotic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000197-two-source-extractors-negligible-error/lean/TwoSource/Threshold.lean#L45-L55
