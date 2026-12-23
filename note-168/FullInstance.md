# Note 168 · A Holt–Klee failure with full-length blocks

[The note](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/closing.tex#L23-L27) reports failures on small instances with shortened blocks. The [full-size replay](face.log) finds one using the actual parameters in the [query theorem's proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L50-L59). This is a legal instance in the support of the construction. One seed alone gives no frequency estimate. The query lower bound assumes an acyclic unique-sink orientation and remains intact.

## Exact instance

For $n=2^{22}=4{,}194{,}304$ and $Q=2^{484}$, the theorem gives $h=2873$, $L=1$ and $P=16$. The $m=2{,}941{,}952$-coordinate instance has $64$ blocks of $45{,}968$ bits each. The script checks that this is the first eligible power of two. In the [product orientation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L44-L48), fix the other $n-m$ coordinates to zero.

Use [the upstream generator](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/code/cube.py#L13-L40) with seed 1. Label the phases with names `()`, `(1,)` and `(2,)` by $B,C,D$ respectively. Take zero-based coordinates $(51,528,22296)$ and express them relative to their $B$ bits $(1,1,0)$, calling the resulting bits $x,y,z$. The first two coordinates toggle whether $B_1$ and $B_2$ are light. The second also toggles $C_{62}$. Each toggled count goes from 2872 to 2873. $B_{64}, C_{63}, D_{62}$ stay light, and all other blocks have at least 22,742 mismatches at all eight vertices.

| $xy$ | First light blocks in order | Last write at the third coordinate | Relative target |
|---|---|---|---|
| 00 | $B_1,C_{62}$ | Leftover coordinates reset to zero | 000 |
| 01 | $B_1,C_{63}$ | $C_{63}$ writes one | 001 |
| 10 | $B_2,D_{62}$ | $D_{37}$ writes one | 001 |
| 11 | $B_{64}$ | $B_{64}$ writes zero | 000 |

The $D$ phase reaches block 37 on the way to block 62. The third coordinate need not lie in the last block of $D$. No branch here descends to a decoy. All other phases can be completed arbitrarily.

## Why three paths are impossible

The [upstream run](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/code/cube.py#L47-L102) returns the projected target $(0,0,x\oplus y)$ for each choice of $z$. The source is 111 and the sink is 000. The first step from 111 reaches 110, 011 or 101. Both 011 and 101 have only one outgoing edge, to 001. Thus deletion of 110 and 001 cuts every directed path between the endpoints. Two internally disjoint paths exist, namely $111\to011\to001\to000$ and $111\to110\to010\to000$. The maximum is exactly two. The [upstream face checker](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/code/check.py#L82-L97) also reports a violation on this three-cube.

## Reproduction

Run `python3 -B face.py /absolute/path/to/crypto-notes` with CPython 3.14 and commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`. [The script](face.py) checks both source files against pinned digests. It stores the generated phase strings and block lists in compact sequences preserving every bit and index. It passes all eight complete $m$-bit vertices through the original `Run` implementation, checking the histories as well as the projected targets. The consistency, acyclicity, unique-sink and path checks run on the resulting three-face. The full replay used about 1.34 GiB peak memory here. Adding `--quick` runs a separate [small diagnostic](quick.log) with $h=64$.
