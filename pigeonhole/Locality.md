# Note 170 · How much degree does the reduction need?

**The pigeonhole lower bound survives.** I checked the conversion that costs a factor of two in the upstream formal proof. A single stronger lemma recovers the paper’s degree one for both pigeonhole and counting formulas. For graph parity formulas it improves degree four to **two**. There are arbitrarily large graphs under the theorem’s actual hypotheses where **no assignment of degree one works**. [The proof of necessity](Planar.md) also distinguishes an ordinary grid from the graph obtained by splitting every crossing.

The degree here is a parameter in the proof. It measures how complicated the substitute Boolean functions and clause identities may be. It is separate from the depth of a Frege proof and the degree of a vertex in a graph.

## From neighborhoods to identities

The [formal definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Ranks.lean#L40-L72) works on all partial matchings of an $m$ by $n$ board. A cell indicator $x_e$ says the matching contains $e$. The unmatched indicator at vertex $v$ is $u_v=1-\sum_{e\ni v}x_e$. The space $B_r$ is spanned by products of at most $r$ cell indicators. The test space $I_r$ is spanned by $u_v$ times products of fewer than $r$ cell indicators.

An interpretation of degree $r$ assigns each variable a Boolean function in $B_r$. For each clause with substituted literal indicators $\ell_i$ it requires

$$
1\in I_r+\sum_i B_r\ell_i.
$$

In particular, the multiplier and the literal may each have degree $r$. Their product can have higher degree.

The [locality condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Locality.lean#L14-L30) gives each clause its own set $W$ of at most $r$ rows and columns. The partners of these vertices, including the possibility of no partner, determine all the clause’s variables. If every vertex of $W$ has a partner the clause holds.

Upstream [first places the failure indicator in $B_{|W|}$, then multiplies by another degree-$|W|$ expression](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Locality.lean#L41-L71). There is a shorter route. Fix the entire list of partners on $W$. Its indicator is the product of one factor per vertex, either $x_e$ for a prescribed partner or $u_v$ for no partner. Each factor has degree one. Each list where the clause fails has an unmatched vertex, so the product already lies in $I_{|W|}$. Sum over those lists. The same proof handles every local function vanishing on covered lists, with its value as coefficient. This includes $W=\varnothing$.

The [existing telescoping identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Locality.lean#L73-L110) gives the remaining term $1-\mathbf 1_{\text{failure}}$ as a sum of literal multiples with local coefficients. Those coefficients lie in $B_{|W|}$. Unused variables can be set to zero. This proves $\mathrm{LocallyTrue}(r)\Rightarrow\mathrm{Interprets}(r)$ for every $r$.

## Impact on the named results

| Formula | Upstream formal route | With the stronger lemma |
|---|---:|---:|
| [Functional and onto pigeonhole](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds/Pigeons.lean#L34-L50) | 2 | 1 |
| [Partition into blocks](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/OtherModuli/Partitions.lean#L21-L27) | 2 | 1 |
| [Tseitin formulas with a grid minor](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/OtherModuli/Tseitin.lean#L58-L103) | 4 | 2 |

The [paper’s pigeonhole identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/bounds.tex#L30-L36) already gives degree one. [Lean uses degree two](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/LowerBounds.lean#L89-L112) and passes from functional pigeonhole to ordinary pigeonhole by clause inclusion. For the graph case [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/moduli.tex#L53-L61) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/OtherModuli.lean#L23-L30) both budget four. In [Theorem 11.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L91-L105) halving the interpretation degree halves the left side of $Cc((p-1)t)^{d+1}<2^s$ for the same rule constant $C$. It leaves [the main exponent](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L20-L29) unchanged. The earlier observation about repeated rules concerns $C$ separately.

## Verification

[Locality.lean](Locality.lean) and [Applications.lean](Applications.lean) check the improved lemma and its applications on the original definitions. The replay also includes [sharper planar counts](Crossings.md) and [an extension concerning the number of distinct binary gates](Gates.md). The [axiom log](lean.log) covers the Lean additions, including that extension’s affine step. The planarity argument is a written proof with [exact finite checks](check.py) and [output](check.log). This audit does not claim a rebuild of all of Note 170.

With Lean 4.34.1, Python 3.10+, the pinned checkout and its usual dependencies, set `HERE` to this directory’s absolute path and run the following from the checkout root.

```sh
cd notes/000017-index-of-encryption-and-complexity-notes
lake build FregeModP.LowerBounds.Pigeons FregeModP.OtherModuli.Partitions FregeModP.OtherModuli.Tseitin FregeModP.Background.Formulas
lake env sh "$HERE/replay.sh"
```

With the toolchain and the corresponding compiled dependencies already on `LEAN_PATH`, run `sh "$HERE/replay.sh"` directly.
