# Note 112 · The last word of a rotating window

**Secondary review of the contracting round.** The [paper’s sequence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000112-quantum-feistel-beyond-birthday/tex/statements.tex#L8-L10) starts at index $2-k$ for a block of $k$ words. The [formal permutation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000112-quantum-feistel-beyond-birthday/lean/FeistelBeyondBirthday/Definitions.lean#L23-L40) stores $n+1$ words, where $n=k-1$, and uses indices starting at zero.

Let $w_i=z_{i+2-k}$. Before step $h$ starting at zero, the formal window consists of $w_h$ through $w_{h+k-1}$. The next word is $w_h+f_{h+1}(w_{h+1},\ldots,w_{h+k-1})$. This is the paper’s update at its index $h+1$. After $r$ steps the result is $z_{r-k+2}$ through $z_{r+1}$. The [formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000112-quantum-feistel-beyond-birthday/lean/FeistelBeyondBirthday/Sanity.lean#L47-L54) treats the final coordinate separately from the shifted coordinates.

For inversion, all arguments to the last function are still in the first $k-1$ positions of the new window. Subtracting its value from the last coordinate recovers the old first word. This gives both inverse identities without any condition on the function itself.

Run `python3 check.py` here for the [9,801 window and inverse checks](check.py) on blocks of two through six words, with [output](check.log). These use toy tables on three symbols. No Lean rebuild or assessment of the main theorem was performed.
