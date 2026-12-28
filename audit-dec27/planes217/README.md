# Note 217 · When can the proof use the actual degree?

**[Finding 75][old] is a wording issue. [Theorem 1.1][paper] survives.** The distinction can change the answer even on a full cover in the supporting estimate. This check identifies exactly when two interpretations of that estimate hold.

The paper counts an edge if some form takes strictly opposite signs at its ends. So do the [Lean definitions][cuts]. Let $r$ be the minimum number of such incident edges at a vertex. The [supporting statement][aux] proves $r\le49\,\mathtt{expectedDegree}(\nu)$ for every admissible law on the exponents. Its [definition][law] takes no forms as arguments and returns $\mathbb E K$, where $K=\sum_g k_g$. The comment identifies this sum with the degree of an affine product. This identification needs a qualification. A nonzero constant factor contributes no ordinary polynomial degree.

For the **original, unshifted** product $P_k=\prod_g\ell_g^{k_g}$, consider its formal total degree or its least [Fourier degree on the cube][fourier]. We assign degree zero to the zero polynomial or function. Lean's `DegreeLE` indeed allows zero for the zero function. The formal degree convention is ours. Neither substitute is the definition used in the supporting theorem.

## Two full covers

Use the [paper's own independent coins][coins] for $n=3,m=5$, with $A=\lceil\log_2(320)\rceil=9$. Each exponent has mass $1/512$ at zero and $2^{j-1}/512$ at $1\le j\le9$. Its mean is $4097/512$. Both examples have exactly one strict cut per edge, hence $r=3$.

* **Formal degree.** Take $2x-1,2y-1,2z-1,0,0$. The [formal domain][cuts] permits the last two equations, which are degenerate and slice nothing. The product is identically zero unless both of their exponents are zero. On that event its degree is the sum of the first three exponents. Thus $49\,\mathbb E\deg P_k=49\cdot3\cdot4097/512^3<3$. This example relies on the enlarged formal domain.
* **Cube degree, using five genuine essential planes.** Reuse the [tied cover][ties]. Take $f(x,y)=x-2y$, $R(x,y)=(1-y,x)$, the four forms $f(R^j(x,y))$ for $0\le j<4$, and $2z-1$. Every vertex lies on one of the first four planes. Whenever all exponents are positive, the product vanishes at every vertex. On other outcomes the cube degree is at most three. Admissibility alone gives $49\,\mathbb E\deg_{\rm cube}P_k\le49\cdot3/64<3$. All five linear parts are nonzero, so the formal degree is exactly $K$.

These counterexamples concern readings of the supporting estimate. The [actual proof][sum] uses the exponent sum only as an **upper bound**, after [moving the planes off the vertices][shift]. At that point the product is nonzero at every vertex. The [uniform fallback][fallback] for zero squared norm is never used. The shift can add cuts, which only increases the count at each vertex. The [source deduction][main] gives $r\le49mA$. For a full cover $r=n$, and either $64m\le n$ or $n<64m\le49m\lceil\log_2 n\rceil$ for $n\ge3$. This proves both numbered conclusions, also in the [affine formulation][affine].

## Exact boundary for each substitute

For a fixed family with $r>0$, the following conditions are necessary and sufficient for $r\le49\,\mathbb E\deg P_k$ to hold for **every** admissible law. For $r=0$ both estimates are automatic.

| Degree used | Necessary and sufficient condition |
|---|---|
| Formal total degree | No affine form is identically zero. |
| Least cube degree | Some vertex avoids all the forms. |

**Necessity.** Let the coin cap $A$ increase with $m$ fixed. The [coin laws][coins] stay admissible for $2^A\ge64m$. A zero factor makes the expected formal degree at most $mA2^{-A}$. If every vertex lies on a form, the expected cube degree is at most $nm2^{-A}$ by a union bound on zero exponents. Both upper estimates tend to zero.

**Formal sufficiency.** With no zero factors, the ordinary degree is the sum of exponents on nonconstant forms. The product of their highest homogeneous parts is nonzero over the reals. Small translations keep the same linear parts and leave nonzero constants nonzero. Apply the [influence estimate][sum] with that degree bound for each perturbed product. This proves the assertion even when every vertex originally lay on a form.

**Cube sufficiency.** Decrease each threshold by the same sufficiently small $\epsilon>0$ as in [the source construction][nudge]. Every strict cut persists. Let $p$ be the all-positive probability. Stop the [sum argument][sum] before it replaces the influences with degree. For every such shift it yields

$$
p r\le12\,\mathbb E\sum_i \operatorname{Inf}_i(P_{k,\epsilon}).
$$

One common vertex avoiding all forms makes $\sum_x P_k(x)^2>0$ for every $k$. Thus each [normalized influence][fallback] is continuous at zero shift. The exponent law is finitely supported, so take the limit in the displayed inequality. Apply [Parseval][parseval] to each **original** product with its actual cube degree. This gives $p r\le48\,\mathbb E\deg_{\rm cube}P_k$, enough because $p\ge63/64$. The limit uses continuity of the influences only. The cube degree itself can jump.

## Removing irrelevant forms from a dependent law

One may keep any subfamily preserving the union of strict cuts. Projecting an arbitrary admissible law directly onto those coordinates can lose the [lowering inequality][law]. Mix two independent height-eight coins with probability $127/128$ and a point mass at $(10,0)$ with probability $1/128$. The all-positive probability $(127/128)(255/256)^2$ exceeds $63/64$. The added atom can only help the lowering inequality for positive pairs. But the first marginal has positive mass at 10 and zero mass at 9.

Instead condition on all discarded exponents being positive, an event $D$ of probability $q\ge p$, then project. The new all-positive probability is $p/q$. For any positive retained vector and any one-coordinate lowering, sum the original inequalities over positive discarded vectors and divide by $q$. The new law is admissible. For retained exponent sum $K_R$, the [bound before rounding][sum] gives

$$
(p/q)r\le48\,\mathbb E[K_R\mid D].
$$

Multiplying by $q$ gives $pr\le48\,\mathbb E[\mathbf1_D K_R]\le48\,\mathbb E K_R$. This recovers the factor 49 with the original *unconditional* retained cost. In particular all constant forms may be deleted regardless of their exponents.

## Checks

[Planes.lean](Planes.lean) verifies both covers from integer affine evaluations, essentiality of the five tied planes, the product collapses for arbitrary positive exponents as specified, coin arithmetic, the failing marginal, summation of restricted shift inequalities, and cancellation of the conditioning factor. [degrees.py](degrees.py) enumerates all 100,000 exponent vectors using integer weights and exact Walsh transforms. It also evaluates the shifted tied cover using $2\ell+1$, a positive rescaling of $\ell+1/2$. The general necessity and sufficiency arguments and the connection to the upstream definitions are written proofs. This standalone check does not rebuild the original project.

Run `sh replay.sh` with Python 3 and Lean 4.34.1. It compares the Lean reports to [expected.log](expected.log) and the exact computations to [check.log](check.log).

[old]: https://github.com/Deicyde/crypto-notes-audit/blob/cf96e83efd359223a916941dd84441d56e16e2cb/proof-scope/Influence.md#L9-L15
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/intro.tex#L7-L23
[cuts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L20-L47
[aux]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L65-L80
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L71-L84
[fourier]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Fourier/Definitions.lean#L27-L40
[coins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/Exponents.lean#L33-L84
[ties]: https://github.com/Deicyde/crypto-notes-audit/blob/21a2b15926b604fd43802a69edcc12f34bbc5fc9/v1-audit/217/README.md#L5-L17
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L23-L54
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L58-L66
[fallback]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/Influence.lean#L19-L43
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing.lean#L68-L95
[affine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Geometry.lean#L87-L107
[nudge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Background/Hyperplanes.lean#L62-L69
[parseval]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/Influence.lean#L45-L53
