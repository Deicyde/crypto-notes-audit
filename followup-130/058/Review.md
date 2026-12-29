# Note 58 · Does the field representation cover the stated degrees?

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000058-minrank-to-lpn/tex/statement.tex#L50-L50) uses a field of $2^f$ elements and refers to a root of a defining polynomial. The [formal input type](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000058-minrank-to-lpn/lean/MinRankToLPN/Definitions.lean#L16-L26) carries a field with a linear equivalence to binary strings of length $f$. This fixes the number of available strings while leaving the ordering of the basis free, as [the authors explain](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000058-minrank-to-lpn/lean/README.md#L36-L36).

**Every positive degree has a witness.** The [existence proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000058-minrank-to-lpn/lean/MinRankToLPN/Sanity.lean#L20-L22) chooses the finite field of degree $f$ and a vector-space basis. Conversely the supplied equivalence forces exactly $2^f$ elements. The boundary $f=0$ would identify the field with the singleton empty string, contradicting distinct zero and one. Its exclusion therefore leaves out no field of the advertised size.

The distinction between a representation and a canonical encoding is already visible in two coordinates. Swapping the coordinates is a linear bijection and changes the string for each of the two basis vectors. Thus the type alone cannot determine the literal order of the bits. This source check concerns only the input representation.

[Finite check](check.py) · [Output](check.log)
