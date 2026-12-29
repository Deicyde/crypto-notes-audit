# Note 121 · Can the random bits choose the input position?

**Theorem 1.1 uses one fixed input position per output bit.** Even a perfectly decodable encoding of degree two that reads just one input bit for each fixed coin value can fail that requirement. The Lean proof supplies the stronger property explicitly.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000121-perfect-encodings-beyond-log-depth/tex/intro.tex#L9-L23) requires decomposability and separately gives degree and locality bounds. The formal [dependence predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000121-perfect-encodings-beyond-log-depth/lean/RandomizedEncodings/Definitions.lean#L35-L36) chooses a set of coordinates that determines a function. In [`IsDecomposable`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000121-perfect-encodings-beyond-log-depth/lean/RandomizedEncodings/Definitions.lean#L53-L71) that function returns the entire function of the random bits. One set has to work for all coin values.

For the identity on two bits $x,y$, take an independent fair bit $r$ and encode by

$$
(r,\ x+r(x+y),\ y+r(x+y))
$$

with arithmetic modulo two. If $r=1$ the data bits swap places. Swapping back decodes the input, and the output of the identity suffices to sample exactly the same encoding. Every bit has degree at most two and uses at most three bits in total. For each fixed $r$, each data position reads one input. Across the two values of $r$, however, the second position reads both $x$ and $y$. Neither input alone determines its function of $r$.

The [final proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000121-perfect-encodings-beyond-log-depth/lean/RandomizedEncodings/Main.lean#L33-L55) carries the decomposability field separately from degree and locality. In the [passage from powers of two to general sizes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000121-perfect-encodings-beyond-log-depth/lean/RandomizedEncodings/Garbling/Theorem.lean#L76-L111), the proof changes only the circuit bounds and keeps the same encoding. In particular $L=\lceil\log_2 n\rceil$ lies between $\log_2 n$ and $2\log_2 n$ for $n\ge2$. Scaling by a constant $A$ that dominates both the input exponent and the threshold covers small sizes without choosing the depth improvement separately for each function. Setting $\delta=0.01$ in [the statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000121-perfect-encodings-beyond-log-depth/lean/RandomizedEncodings/Statements.lean#L15-L31) recovers the printed depth guarantee.

Run `python3 check.py` here to reproduce the [eight input and coin cases](check.py) and [output](check.log). This is a test of the definitions and a source review of the proof, with no new Lean build.
