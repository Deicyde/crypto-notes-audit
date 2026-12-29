# Note 77 · A missed match and an incorrect bit

**A missed match contributes zero to disagreement.** The [paper][paper] and [formal definition][model] both assign zero to both parties if there is no match. The [formal estimate][slack] includes a missed-match term because the proof compares the entire run with an ideal experiment in which Bob always points to a place. That comparison is stronger than agreement alone.

We can bound honest disagreement directly. Fix the instance and both index lists before drawing the uniform string $r$. A missing match gives agreement. A match between identical indices also gives agreement. For a match between distinct indices $i,j$, the two parities differ exactly when $r\cdot(i+j)=1$ over the two-element field. Exactly half of the strings satisfy this equation, since changing one coordinate where $i,j$ differ pairs every solution with a nonsolution.

Consequently the exact disagreement probability equals one half the probability that the selected indices are distinct and matched. This latter event requires a noninjective value function. The [formal probability bound][collision] therefore gives

$$
\Pr[\text{disagreement}]\le\frac{4^\ell}{2\cdot2^{\ell^2}}.
$$

At $\ell=4$ the direct upper estimate is $1/512$. [Lemma 8.5][bound] uses $e^{-16}+1/256$ instead, already sufficient for the [final correctness step][proof]. The independent argument tightens the agreement estimate while leaving the stronger distributional comparison untouched.

The script checks every pair of indices and every parity string through six bits.

Run `python3 -B check.py` here for the [independent check](check.py) and compare the [output](check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000077-key-agreement-from-triangle-detection/tex/protocol.tex#L10-L17
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000077-key-agreement-from-triangle-detection/lean/TriangleKeys/Definitions/Construction.lean#L63-L84
[slack]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000077-key-agreement-from-triangle-detection/lean/TriangleKeys/Protocol/Ideal.lean#L21-L22
[collision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000077-key-agreement-from-triangle-detection/lean/TriangleKeys/Protocol/Ideal.lean#L24-L32
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000077-key-agreement-from-triangle-detection/lean/TriangleKeys/Protocol/Ideal.lean#L48-L70
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000077-key-agreement-from-triangle-detection/lean/TriangleKeys/Protocol/Parties.lean#L55-L64
