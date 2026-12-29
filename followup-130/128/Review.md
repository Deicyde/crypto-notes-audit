# Note 128 · Which adjacent outputs can be exchanged?

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000128-lossy-tdf-from-io-szk/tex/setting.tex#L70) asks for permutations of $m$-bit words, for $m≤k$, and a swap of two neighboring outputs. The [Lean correctness lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000128-lossy-tdf-from-io-szk/lean/LossyFunctions/Permutable/Correctness.lean#L101-L116) takes two words $y,y'$ satisfying $\operatorname{number}(y')=\operatorname{number}(y)+1$.

This equation is in natural numbers. At $m=0$ there is one value and no neighbor. For $m≥1$, the admissible first values are precisely $0,…,2^m-2$, giving $2^m-1$ choices. At the last pair, the required strict upper bound is $2^m-1<2^m$, which still holds. A wrap from the all-ones word to the zero word would violate the hypothesis. This is the ordinary linear ordering used for the paper’s neighbor swaps.

To check direction, let $π$ be the original permutation and let $τ$ exchange the two outputs, or be the identity when the flag is off. The required inverse on $τ(π(x))$ returns $x$. Since $τ$ is its own inverse, this specifies the inverse on every value. The proof obtains the backward equality first, then applies the forward map to it and uses the inverse law. The [family implementation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000128-lossy-tdf-from-io-szk/lean/LossyFunctions/Permutable/Family.lean#L29-L34) cancels the encoding and takes both identities from that same theorem.

This checks the functional interface of the cited permutation construction only. It is a written argument, without an upstream rebuild.

The [test](check.py) enumerates all permutations on domains of up to three bits, both flag values and all adjacent pairs. At three bits this covers 564,480 cases. Run `python3 -B check.py` here and compare the [output](check.log).
