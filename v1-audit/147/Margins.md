# Note 147 · Must the candidate bits depend on the input?

**No.** The [paper][paper] fixes the candidates before choosing the input. [Lean][lean] chooses the input first. In fact, for any one maximizing allocation, a single set of free bits works at **every** input that passes all the margin checks. Gate outputs may differ between those inputs. Each gate stays constant on the subcube around each one, as [Theorem 1.2][statement] requires.

## Fixing both sets in advance

Start from the [weak threshold test][def]. Lower each threshold halfway toward the largest failing sum, including the original threshold minus one as a fallback. This keeps every old tie on the accepting side and gives [positive distance][strict] from the threshold at every input. Zero weights are harmless. Buying a batch containing one would give [zero scale at positive cost][scale], so removing that batch would strictly increase [profit][profit].

Fix an optimal allocation. Call an input good if, for every gate and every off dial $j$, fewer than $r_j$ unsold bits satisfy
$|w_i|/|\ell(x)|\ge 40/u_j$. The [off-dial estimate][off] and [sum of exceptions][except] give the good inputs probability at least $31/32$ under the paper's weighted law.

1. Rank unsold bits by decreasing absolute weight, breaking ties once. Each gate removes its first $r_{j_g}$ bits, or all if fewer, where $j_g$ follows its last purchase and is zero for no purchase. This order works at every input because all shares for a gate have the same positive denominator. The [count][lean] leaves at least $n/2$ common candidates.
2. A surviving rank $t$ lies in $r_j<t\le 2r_j$ for some $j\ge j_g$. That dial exists since $r_j<t\le n$. It is off, so at **every** good input the share is below $40/u_j$, even for ties. Each block has at most $r_j$ ranks. The [two numerical estimates][bounds] give individual shares at most $1/(4L)$ and total at most $n/(4k)$ for each gate.
3. For each gate separately, minimize its absolute margin over the good inputs. At that minimum **every share of this gate** is maximal, so both estimates hold for the vector of worst shares. There need not be a simultaneous minimizer across gates. Apply the [sampling bound][sample] to these vectors. At most $m2^{-L}=1/32$ of the uniform candidate $k$-subsets fail for some gate. Every other subset works at all good inputs by the [sign test][sign], which uses absolute weights for either sign.

This strengthens the [formal conclusion][main] used [inside a subcube][within] in the [parity reduction][layers]. We [checked the common choice and the input probability in Lean](Bridge.md). The probability estimate for the fraction of candidate subsets is a written deduction.

## An equality case at the actual dimension bound

Take $m=2$, $k=37$, $n=7{,}400{,}000=10^5mk$. Both gates use the same signed sum $s$ with 925,000 weights of each sign of unit magnitude and all others zero. Use thresholds 0 and 2, lowered to $-1/2$ and $3/2$.

**All dials off is the unique optimum.** The [powers][parameters] sum to $D=144164$ and every possible scale is at most 603. Write $T$ for the sum of powers purchased in a competing allocation. Where both margins exceed 8192, the weight relative to all off is at most $(65/64)^T<2^{T/2}$ for $T>0$. Else both margins are at most 8194. This part contributes at most $2^n(8194^2+603^2)^D$. Complement the negative bits. Fixing 32,772 of the active transformed bits to one and requiring at least half of the remaining active bits to be one gives at least $2^{n-32773}$ inputs with both margins above 16,384. Thus the second contribution divided by the all-off total is at most $2^{32773-D}$. Together these ratios fall below the price factor $2^T$ for any purchase.

At $s=-302$ or $303$ one gate has **exactly** $r_3=1{,}850{,}000$ bits meeting the heavy cutoff with equality. Both inputs fail. Good sums are exactly $s\le-303$ or $s\ge304$. The two minimum margins occur at **different** sums, $-303$ and $304$. Even with opposite tie orders, 6,937,500 candidates survive and any 37 of them use at most $74/605$ of either margin.

[Python](margins.py) checks the inequalities and all 1,850,001 attainable sums using exact arithmetic. Run `python3 -I -B margins.py | diff -u margins.log -` to reproduce the [log](margins.log). The count of sums does not measure their probability.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/proof.tex#L109-L127
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Candidates.lean#L91-L126
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L42-L47
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Definitions.lean#L23-L28
[strict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Margins.lean#L56-L68
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Allocation.lean#L38-L50
[profit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Allocation.lean#L75-L95
[off]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Allocation.lean#L208-L228
[except]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Parameters.lean#L135-L151
[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Parameters.lean#L153-L169
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/FreeBits.lean#L16-L41
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Margins.lean#L42-L52
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube.lean#L18-L43
[within]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube.lean#L90-L106
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Layers.lean#L104-L115
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/proof.tex#L53-L77
