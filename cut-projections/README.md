# Note 185 · Can extra vertices lower the cost?

**No.** For the paper’s exact parity cost profile on $2h$ variables with right side $a$, the minimum cost at the all-zero input is $\lfloor(h-a)^2/2\rfloor$. This allows arbitrarily many auxiliary vertices, arbitrary edges among them and arbitrary nonnegative weights in an undirected network.

[The proof](Projection.md) gives a more general formula for concave symmetric costs whose second difference vanishes at the center or next to it. The key is to choose optima coherently across all inputs of the same weight, including when individual inputs have ties.

This removes the minimum-vertex hypothesis from [the earlier bound](https://github.com/Deicyde/crypto-notes-audit/blob/115aacf183b0aea57b223c56298bc3fa7f07356e/graph-cuts/Corners.md). It does not change the original graph theorem or establish an optimum for gadgets with a different cost profile.

## Reproduction

Run `bash check.sh` with Python 3.10 or newer. It verifies package hashes and compares the finite checks against [projection.log](projection.log). The proof is written. The checks enumerate Boolean patterns through six variables and include tied minima, four-terminal networks, 1,820 symmetric profiles and the one-direction-only variant.
