# Note 125 · A fixed table and a growing input capacity

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000125-sfe-without-ot-oracle/tex/definitions.tex#L40) fixes the finite input sets independently of the length parameter. Its [evaluation guarantee](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000125-sfe-without-ot-oracle/tex/evaluation.tex#L8) places “for all large” after the choice of the function. That order matters for zero error.

For the chosen table take the largest line number assigned to an encoded row or column, adjoining zero to this finite set before taking its maximum. Call it $M$. Once $κ≥M$, the construction’s capacity $2^B$ exceeds $κ$ and hence every line number. The [Lean proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000125-sfe-without-ot-oracle/lean/EvaluationWithoutOT/Release/Parameters.lean#L62-L69) gets the same common threshold by moving the eventual condition over each finite set of indices. With the two fit conditions, both parties return the value of the tile, which equals the table entry.

A different table at each length could have more than $2^B$ different row indices and would need its own capacity argument. Nothing in this step gives one threshold uniform over all tables. In the [final assembly](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000125-sfe-without-ot-oracle/lean/EvaluationWithoutOT/Release.lean#L29-L36) the table has already been chosen when correctness is invoked. The order agrees with the stated guarantee.

This written check assumes the paper’s typical table condition and concerns honest output only.

An [illustration](check.py) uses the smallest power of two above the length parameter as a capacity. It checks 65,536 fixed assignments and contrasts them with 257 growing index sets. This isolates the quantifier argument from the specific tag construction. Run `python3 -B check.py` here and compare the [output](check.log).
