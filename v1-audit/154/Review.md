# Note 154 · The matching bound keeps the full matrix size

**Verdict.** Given [Theorem 5.3(a)][paper], every set $K$ in part (b) actually needs size at least $(1-\varepsilon)2^{cn}$, with the **same** graphs and $c$, for all sufficiently large even $n$ and every $0\le\varepsilon<1$. The paper and [Lean statement][statement] allow one less. The improvement comes from using all odd cuts together. It does not remove the factor $1-\varepsilon$ when $\varepsilon$ varies with $n$.

## Why the extra dimension disappears

Take any [order-$r$ formulation][definition] of $K$ and lift every matching column once. The [general lemma][lemma] gives a factorization of order $r+1$. Stop [just before the extra scalar block][block], when the certificate is

$$
S_{ij}=\operatorname{tr}(A_i Z_j)+\mu_i,\qquad A_i,Z_j\succeq0,\quad \mu_i\ge0.
$$

For the [actual matrix][slack], a fixed edge crosses $2^{n-2}$ odd sets. Choose its inside endpoint, then any even subset of the remaining $n-2$ vertices. Each matching has $n/2$ edges. Counting all $2^{n-1}$ odd rows, including complementary rows separately, gives the same column total $(n-4+4\varepsilon)2^{n-3}$ for every matching, even on the sparse graph.

Set $H=\sum_i A_i$. Then $C=\operatorname{tr}(H Z_j)$ is the common column total minus $\sum_i\mu_i$. **Why is division safe?** By [part (a) at zero][rank], the unshifted matrix has PSD rank strictly above one for large even $n$. Empty or identical columns would admit order one. Two columns thus differ in some row, and adding any $\varepsilon$ preserves that difference. In the larger entry the trace is strictly positive, since both traces are nonnegative and their offsets agree. Hence $C>0$ for every column. This argument uses the graph being chosen before $\varepsilon$, without assuming the shifted rank bound exceeds one.

Replace each $A_i$ by $A_i+(\mu_i/C)H$. These matrices stay PSD and their pairings with the same $Z_j$ give exactly $S_{ij}$. Thus the PSD rank is at most $r$, proving the claim. At zero, [the supergraph argument][end] now gives [Theorem 1.1][intro] without halving the exponent. The source's weaker estimate is valid.

## Can a singular formulation defeat the certificate?

The [Lean reduction][reduce] averages just the chosen lifts, obtaining $R^2$. Every lift is dominated by the number of columns times $R^2$, so it kills $\ker R$. Inverting $R$ on its range gives PSD preimages under $Z\mapsto R Z R$. The transformed slice contains the identity. It can lose other points of $K$, but it preserves every column, and every transformed feasible point still maps into $K$. This suffices for [the certificate][dual].

An independent check uses separation. In the transformed symmetric affine slice $L$, let $s$ be one valid affine slack. The open convex set of $(Y-X,s(Y)+t)$ for $Y\in L$, $X\succ0$, $t>0$ excludes zero. Separate it from zero by a nonzero functional $(W,\alpha)$ nonnegative on the set, using the trace pairing. Varying $X,t$ gives $W\preceq0$ and $\alpha\ge0$. If $\alpha=0$, taking $Y=I$ and $X\to0$ forces $W=0$. Thus $A=-W/\alpha\succeq0$. Letting $X,t\to0$ makes $s(Y)-\operatorname{tr}(AY)$ nonnegative on all of $L$, hence constant by affinity. No attainment of a minimum over $K$ is needed.

The restriction matters even for a genuine matching formulation. Represent $\mathrm{PM}(K_6)$ by 15 diagonal weights $\lambda_M$ summing to one, plus a block $\left(\begin{smallmatrix}1&t\\t&0\end{smallmatrix}\right)$. Project to $\sum_M\lambda_M\chi_M+t e_{03}$. PSD forces $t=0$, so the image is exact. Put all weight on $\{03,12,45\}$. For $U=\{0,1,2\}$ at zero shift, the slack along this affine line is $t$. A certificate on the entire original line would give $t=d+a+2bt$ for every real $t$, with $d\ge0$ and PSD multiplier block $\left(\begin{smallmatrix}a&b\\b&c\end{smallmatrix}\right)$. This forces $a=0$ and $2b=1$, impossible for PSD. Neither proof needs this uncompressed identity.

## Evidence and limits

[Offset.lean](Offset.lean) checks the general absorption step for arbitrary real Gram columns, plus the two block arguments. Every real PSD matrix has a square Gram factor. [Lean output](Offset.log) lists the axioms. [cuts.py](cuts.py) enumerates all odd rows and perfect matchings of $K_4,K_6,K_8,K_{10}$ and tests noncommuting factors on $K_6$ with exact fractions at shifts $0,1/2,1-2^{-100}$ ([output](cuts.log)). The general counting and application above are by hand. This pass assumes part (a) and does not rebuild the upstream proof.

Replay with Python 3.10+ and Lean 4.34.1 in the [pinned Mathlib environment][env].

~~~
python3 -I -B cuts.py
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Offset.lean
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L26-L38
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L29-L38
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L26-L51
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L19-L24
[block]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Formulations/Factorization.lean#L81-L102
[slack]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L91-L95
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching.lean#L43-L83
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/intro.tex#L16-L18
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Formulations/Factorization.lean#L47-L61
[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Formulations/Duality.lean#L71-L108
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching.lean#L18-L29
[env]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L10-L13
