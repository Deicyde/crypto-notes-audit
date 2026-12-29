# Note 116 · What a permutation of wire positions means

**Secondary review of the wiring convention.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000116-spn-prp-from-lpn/tex/intro.tex#L9-L9) places the permutation after a layer of independent substitutions. The [formal definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000116-spn-prp-from-lpn/lean/SpnFromLpn/Definitions.lean#L22-L39) treats a block as a function on positions and uses the inverse permutation when reading an output coordinate.

If the bit at position $p$ is sent to $L(p)$, then the bit at output position $q$ must have come from $L^{-1}(q)$. Hence the new block is $v\circ L^{-1}$. Substituting $q=L(p)$ gives exactly [`rewire_moves`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000116-spn-prp-from-lpn/lean/SpnFromLpn/Sanity.lean#L107-L111). In particular, if two input blocks agree at $p$, their new blocks agree at $L(p)$.

A swap is its own inverse and would fail to test which direction was intended. For the cycle sending position zero to one, one to two and two to zero, a lone one at position zero must end up at position one. Our test includes this cycle and every other permutation of four positions, with all possible four-bit inputs.

Run `python3 check.py` here for the [384 comparisons](check.py) and [output](check.log). This review concerns the movement of bits only. No Lean rebuild or assessment of the main theorem was performed.
