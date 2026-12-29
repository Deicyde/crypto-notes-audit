# Note 119 · The billion-bit example with the stated constants

**The published estimate holds with room to spare.** At 100 parties and degree two, the formal lower bound exceeds 1,097,091,304 bits even using the larger errors allowed in the formal example. This is a total over the parties.

The [introduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000119-low-degree-dealers-exponential-shares/tex/intro.tex#L10-L14) gives a fixed-degree asymptotic statement and a concrete claim for perfect quadratic schemes. [Theorem 4.4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000119-low-degree-dealers-exponential-shares/tex/proof.tex#L29-L37) uses a single exceptional set for all the indicated degrees at fixed errors. [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000119-low-degree-dealers-exponential-shares/lean/LowDegreeSharing/Statements.lean#L15-L43) keeps that order and measures the [sum of the logarithms of alphabet sizes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000119-low-degree-dealers-exponential-shares/lean/LowDegreeSharing/Definitions.lean#L104-L105). The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000119-low-degree-dealers-exponential-shares/lean/LowDegreeSharing/LowerBound.lean#L78-L108) takes a union over degrees, then uses one pair of errors to cover every smaller pair by monotonicity. This avoids taking a union over uncountably many error parameters.

For $n=100$, $d=2$ and $\delta=\varepsilon=1/4$, the gap is $1/4$. Since $\log_2 100<7$, the degree lies within the theorem’s range. The share bound reduces to

$$
B=\frac12\left(\frac{2^{100}}{120}\right)^{1/3}-12.
$$

An integer $m$ lies strictly below $B$ precisely when $120[2(m+12)]^3<2^{100}$. The largest such integer is 1,097,091,304. With $W=\binom{100}{50}$, the exact comparison $W/2-7\ge 10^{28}$ gives $100\cdot 2^{-W/2}<2^{-10^{28}}$. Both comparisons use integer arithmetic.

The [asymptotic proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000119-low-degree-dealers-exponential-shares/lean/LowDegreeSharing/LowerBound.lean#L110-L147) also checks a subtle domain condition. Its intermediate exponent estimate needs $x\ge0$. At fixed positive degree, $n/(d+1)-\log_2 n$ is eventually positive. A scheme of size at most one would violate the estimate at $x=0$, so the proof can then use the logarithm of the actual size. The loss $\log_2 n$ is sublinear as required.

Run `python3 check.py` here to reproduce the [exact comparisons](check.py) and [log](check.log). The asymptotic argument was checked against the source. No Lean rebuild was performed.
