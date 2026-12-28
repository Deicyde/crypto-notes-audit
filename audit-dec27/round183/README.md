# Note 183 · Does rounding preserve the promised saving?

**Yes.** The [paper’s proof of Theorem 1.1][proof] picks a rational δ between one third and one half of the gap above two. Lean’s [parameter lemma][choice] asks only for the upper bound and positivity. Those conditions permit much smaller savings. But the [graph proof][graph] accepts **every** admissible δ. An explicit choice meets the paper’s lower bound as well, and gives an exact power of two for the grid side. Rounding preserves the guarantees of both [numbered statements][claims].

## One choice before the clique size

For graphs put $g=\omega-2$ under the hypothesis $\omega>2$, so $0<g\le1$. Take

$$
d=\lceil8/g\rceil,\qquad \delta=4/d,\qquad \kappa=2/d,\qquad q=2^d.
$$

Here $d$ is an integer chosen for the grid, separate from the common denominator in the paper’s multiplication routine. Since $8\le dg<8+g\le9$, we have $g/3\le \delta\le g/2$ and $0<\delta<1$. In the [paper][grid] and [Lean][params], $q=\lceil2^{4/\delta}\rceil$ is now exact. For a rational $g=a/b$ one can take $d=(8b+a-1)\mathbin{\mathrm{div}}a$ using integer division.

For [Theorem 1.2][field], use $g=\min(\gamma,1)$ to choose the grid. The saving in arithmetic operations is $\eta \gamma$, since $\delta\le \gamma/2$ still holds. The choice precedes $K$, the price $\tau\ge2+\gamma$ and the field. These formulas give fixed parameters for each margin. They do not compute $\omega$ or require its value as a machine input. The [allowed constants][grid] can depend on the parameters. The [separate review](../../v1-audit/183/Review.md) discusses uniform costs under a different grouping argument.

## How much is saved?

Writing $\ell=\ln 2$ and using $\ln q=d\ell$, the graph saving $s=\eta g/2$ satisfies

$$
s=\frac{g}{d^3 2^{4d}\ell},\qquad
\frac{g^4 2^{-32/g}}{11664\ell} \le s \le \frac{g^4 2^{-32/g}}{512\ell}.
$$

Indeed, with $u=2^{32/g}$ we have $u\le q^4<16u$. Multiply by $512\le(dg)^3\le729$ and use $s\ell q^4(dg)^3=g^4$. The constants are sharp for **this rule** over $0<g\le1$. The upper bound is attained whenever $8/g$ is integral. As $g$ approaches one from below, $d=9$ eventually, $(dg)^3$ tends to 729 and $q^4/u$ tends to 16. This comparison makes no assumption about which values the actual graph exponent could have. At $g=1/4$, for example, $q=2^{32}$ and $s=1/(2^{145}\ell)$.

## Which equalities count?

For squared distance $D$ in dimension $m$, the [formal predicates][tests] become

* **Near** when the points are distinct and $dD<2m$.
* **Kept** when $d\,|6D-(q^2-1)m|\ge6m$.

The [palette][compute] uses $h=\lfloor2m/d\rfloor$. At an integral cutoff, $D=h$ fails the strict test. The [degree proof][degree] only needs containment in the Hamming ball of radius $h$. This leaves the [earlier coloring difference](../../v1-audit/183/Greedy.md) intact.

For $d=m=8$, $q=256$, pair the origin with each vector below, appending four zero coordinates.

| First four coordinates | $D$ | Near | Kept |
|---|---:|---|---|
| $(0,0,1,1)$ | 2 | no | yes |
| $(0,3,207,211)$ | 87,379 | no | yes |
| $(0,0,206,212)$ | 87,380 | no | no |
| $(0,1,206,212)$ | 87,381 | no | yes |

The pairs at both endpoints of the window are kept. For [embedding][embedding] $N>0$ points the source uses $m=\lfloor\log_q N\rfloor+1$, so $N<q^m\le qN$ even at exact powers, where the upper bound is attained. At $N=0$ it takes $m=1$ and budgets $q(N+1)$ instead.

## Checks and limits

Run `sh replay.sh` with elan, Lean 4.34.1 and Python 3.10 or later. The script compares ten strict Std [reports](expected.log) and the [finite results](expected-python.log) against fresh runs.

* [Rounding.lean](Rounding.lean) checks the integer ceiling and rational exponential bounds after taking the power $a$. It proves both comparisons and the saving estimates with denominators cleared. For arbitrary real margins, the ceiling characterization, monotonicity of real powers, logarithm identity and endpoint limits are written arguments. The script does not compile the upstream algorithms.
* [check.py](check.py) tests 324 rational margins, including 73 exact upper bounds, and 167,797 distances near the cutoffs. Those scalar distances need not all be attainable. The six reported vectors are genuine grid points.

[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/counting.tex#L3-L20
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L3-L16
[claims]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Statements.lean#L11-L27
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm.lean#L40-L55
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L79-L96
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Operations.lean#L27-L38
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L21-L42
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L109-L119
[compute]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Computing.lean#L38-L56
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L156-L172
[embedding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Computing.lean#L74-L95
