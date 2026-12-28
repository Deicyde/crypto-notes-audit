# Keeping all 19m clauses in their original order

This is an alternative way to meet [Lean’s stronger input restriction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L30-L58). The [upstream Lean proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings/DistinctVariables.lean#L69-L83) already meets it by repeating blocks. The argument below keeps the clause count of [Appendix B.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L23-L29).

Let $m=2^\lambda$ and $P=B^j$ be the least power of $B\ge2$ strictly greater than $6m$. Use printed names $q$ through $q+6m$, with internal indices one less.

* If $P\le13m$, keep $q=P$. Then $q+6m\le19m$ and $q+6m<2P\le BP$.
* Otherwise take $q=P/B$. Minimality gives $q\le6m$, so $q+6m\le12m<P=Bq$.

Thus every name has the same digit count and the maximum fits. The header, if present, gives $q+6m$ and $19m$. For two source clauses in decimal this changes `p cnf 112 38` to `p cnf 22 38`. The shift is a bijection on the used names. Transporting any assignment along it preserves every literal value and every within-clause distinction. This preserves satisfiability in both directions, including which member of a promised pair is satisfiable.

## Local access

For the [paper’s local reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L34-L43), order the clauses in the three ranges of sizes $m,9m,9m$, with the positive shared literal before the negative range. Use the same order before and after renaming. For a [fixed format](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L13-L32), each range has a fixed sign pattern, hence a constant stride for each $\lambda$. Include a clause separator in each stride and omit the very last separator. Account for the header and final word separately. The paired output has two equal-length parts with the prescribed separator.

The power search takes $O(\lambda)$ multiplications. Both choices of $q$ have $\Theta(\lambda)$ digits for fixed $B$, so the output length is $\Theta(m\lambda)$ and at least $m$ since digit words are nonempty. Division with remainder locates a requested clause and bit. Read three source literals for a replacement clause, or recover $i,p,p'$ from the consistency clause’s index $9i+3p+p'$. Repeated division produces the needed digits. All counts and offsets fit in $O(\lambda)$ bits and these operations take polynomial time in $\lambda$.

## Replay

[repair.py](repair.py) checks all 4,096 two-clause sources against all assignments to the 13 used output names using bit sets. It also compares a direct [DIMACS serialization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L62-L97) with a byte reader over fixed-width input bits. For $d$ digits per name the three row lengths are $3d+5,3d+7,3d+8$ bytes, including the terminating newline. The [log](repair.log) covers both orders of one satisfiable and one unsatisfiable input for each $\lambda=1,\dots,9$, including headers, signs and the empty pair separator. These finite checks supplement the argument above.
