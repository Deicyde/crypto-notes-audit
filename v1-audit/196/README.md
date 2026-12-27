# Note 196 · One explicit constant for every degree

**Theorem 1.1 survives.** For every $n\ge3$ and every generating set of $S_n$ or $A_n$, the [paper][paper] and [Lean][statement] give the same word-length bound $\exp(C\log^3 n/\log\log n)$ for every group element. One constant works for all choices. Even when the set omits inverses, [every letter must belong to the given set][words]. The undirected Cayley graph bound follows separately.

**Does $10^7$ work for every $n$?** [Lean][diameter] uses it for the eventual estimate and then takes a maximum with an unspecified cutoff factorial. Below I show that $10^7$ itself suffices by changing where the proof switches from mixing tuples to estimating the regular representation. This is a written deduction using the pinned lemmas. I checked the endpoint arithmetic independently, without a new Lean build.

## Start with the small degrees

Write $L=\log n$, $H=\log L$, $F=L^3/H$, with natural logs. Set $N=5\cdot2^{28}$. Then $21<\log N<21.1$ and $3<\log\log N<3.1$.

For $3\le n\le N$ the [finite-group word bound][finite] gives length at most $n!$. We have

$$
\log(n!)/F\le nH/L^2\le N\cdot3.1/21^2<10^7.
$$

Indeed $e^L\log L/L^2$ increases for $L>1$ since $1+(L-2)\log L>0$.

## Mix nearly half the points

Assume $n\ge N$. Put $t=\lceil10^6 L^2/H\rceil$. Then $t\ge L$ gives $t\log t\ge10^6 L^2$. Also $t<n/3$ by checking $(10^6L^2/H+1)/n$ at $N$, after which it decreases. Both groups [act transitively][transitive] on ordered distinct $t$-tuples because $t\le n-2$. The [initial walk][start] rests or takes an original generator and mixes $t$ points after $m=n^{4t+4}$ steps.

The [published doubling theorem][doubling] assumes $v\le n/3$. Its **proof** still works at every tuple length $v$ past the [threshold][def] with $v\le15n/32$. The [only size checks][doubleproof] after taking $j=\lfloor v\log v/(16L)\rfloor$ require room for $v+j$ and for [twice that many][giveback]. Indeed

$$
2(v+j)\le 2(17/16)(15/32)n=255n/256.
$$

This keeps every use of the level expansion within its range. [Finding 63][levels] concerns a quotient outside the range. The [low-level step][low] is used only for $1\le k\le v/4$. In the high-level estimate the [level expansion][levelid] never requires division by a vanishing $\binom{v}{k}$.

By the [collision comparison][compare], each doubling then mixes $\lfloor v+v\log v/(40L)\rfloor$ points, since the collision bound $1+3/v$ is below two. Double the walk until it mixes $s=\lfloor15n/32\rfloor$ points. Overshooting is harmless by [monotonicity][mono]. The threshold persists and each step raises $\log\log v$ by [at least $1/(43L)$][growth]. Thus the number $q$ of doublings satisfies $q\le43L(H-\log\log t)$ and $2^q\le L^{30L}$ since $43\log2<30$. Call the resulting walk law $\eta$.

## Check the cost of the remaining points

The distinction in [finding 64][walk] matters here. Use the [comparison law][sym] $\nu$ of $g^{-1}g'$ for independent draws from $\eta$. Its transforms are [positive semidefinite][pos]. Its expected number $T_s$ of fixed tuples equals the [collision score][collision] of $\eta$, hence is at most two. The analysis can use inverses while the walk itself stays directed.

There is an obstacle to simply substituting $N$ into the [eventual estimate][forty]. Its numerical test uses $[2n^2(en)^{n^{1/4}}]^{2^{40}}$ before comparing with $e^{n^{1/3}}$. At $N$, even $2^{40}\log N>N^{1/3}$. The following shorter schedule avoids this numerical loss.

Starting at $v=s$, increase $v$ by $j=\min(n-v,\lceil0.0601v\rceil)$ and square the comparison law each time. Since $s/n>e^{-0.8}$,

$$
0.0601+1/s < (1-0.8/21)/16 \le \log v/(16L).
$$

So [Proposition 5.1][add] applies until $n$ is reached. Thirteen steps suffice because $(15/32-1/N)1.0601^{13}>1$. Any extra squarings at $n$ cost at most the [square of the trace][pos]. Put $K=2^{13}$ and $D=n^2(en)^{n^{1/4}}$. Each [step][cost] sends a trace bound $B$ to at most $DB^2$. Therefore

$$
T_n(\nu^K)\le (2D)^K,\qquad 2K\log(2D)<0.053n.
$$

The last inequality follows at $N$ using $N^{1/4}<192$, then by decrease of $(\log2+2L)/n+(1+L)n^{-3/4}$.

Retain the original level split at $\lfloor n/3\rfloor$, where $T_{\lfloor n/3\rfloor}(\nu)\le2$. The [high-level bound][high] on $\nu^{2K}$ is at most $e^{0.053 n}/2^{\lfloor n/12\rfloor}\le e^{-0.004 n}\le1/n$. The [two low-level sums][near] contribute at most $16/\lfloor n/3\rfloor\le49/n$. This uses the [same three sums][split] with $2K\ge3$.

Apply the [Fourier estimate][fourier] to $4K$ copies of $\eta$. Even including Lean's factor $4K$, the error is at most $4K\cdot50/n=1{,}638{,}400/n<1$. Hence [one parity class is reached][sign]. For $A_n$ it must be the even class. For $S_n$ one odd generator reaches the other class. Identity rests can be deleted. The maximum length is bounded by $4K\,2^q m+1$, whose logarithm is at most

$$
(4t+4)L+30LH+16\log 2
\le (4\cdot10^6+39)F<10^7 F.
$$

The [rational checker](constants.py) verifies the numerical inequalities with exponential series and geometric tail bounds. The monotonicity arguments above extend them to the full ranges. Replay the [log](constants.log) with `python3 -B constants.py | diff -u constants.log -`.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L7-L17
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L18-L31
[words]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Background/Words.lean#L14-L22
[diameter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L76-L117
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Background/Words.lean#L46-L62
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/FewPoints.lean#L128-L153
[doubling]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L39-L52
[doubleproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L86-L126
[giveback]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L53-L70
[levels]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/findings-62-65/Levels.md#L11-L18
[low]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L19-L37
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L47-L58
[growth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Threshold.lean#L58-L93
[walk]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/findings-62-65/Walk.md#L74-L76
[sym]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L23-L24
[pos]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Fourier.lean#L83-L106
[collision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L26-L36
[add]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/AddingEntries.lean#L17-L29
[high]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Regular.lean#L74-L95
[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Regular.lean#L97-L143
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Regular.lean#L155-L170
[forty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Regular.lean#L54-L63
[fourier]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/WholeGroup.lean#L74-L92
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Sign.lean#L40-L59
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L45-L64
[transitive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L16-L22
[levelid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L42-L61
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L69-L73
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Regular.lean#L41-L52
