# Note 167 · Equations, atoms and encoded bits

The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/README.md#L5-L11) describes $N$ equations. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/intro.tex#L13-L26) counts equations **plus** unknowns, and [`CubeRootBound`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Statements.lean#L57-L67) uses **at most** $N$ such atoms. The cube-root power is valid for all three of these conventions on worst-case inputs. Exact counts require a short extra argument. Raw Turing input bits are a different size parameter.

## Exact grid counts

Fix modulus $q>1$ and side $m\ge1$. From the [grid coordinates and local data](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Construction.lean#L13-L77), the numbers of unknowns $U$ and rows $Q$ are

$$
U=3m q^3(2+(m-1)q)^2,\qquad
Q=\sum_{i=0}^3 Q_i,\qquad
Q_i=\binom3i 2^{3-i}(m-1)^i q^{6+3i+\binom i2}.
$$

An edge has two transverse coordinates. Each interior coordinate adds one face to the two already present. The unknown includes one edge value. At a vertex with $i$ interior coordinates there are $3+i$ incident edges and $3+2i+\binom i2$ incident faces. Every assignment on these cells extends to a global assignment. Each incident edge has precisely one compatible unknown and its coefficient is a unit, so the number of nonzero coefficients is $J=\sum_i(3+i)Q_i$. For example $q=2,m=1$ gives 96 unknowns, 512 rows and 1,536 nonzero coefficients.

## From at most to exactly

The [formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Theorems.lean#L30-L63) bounds $U+Q$ by $C m^3$ with $C=32q^{18}$. For large $N$, take $m=\lfloor(N/C)^{1/3}\rfloor$. Add $N-Q$ dummy rows to each system for exactly $N$ equations, or $N-U-Q$ for exactly $N$ total atoms. Each dummy is a separate equation atom for $0=0$. Its unary right-hand-side relation for zero is true. All other new relation entries are false. The [system type](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L249-L282) permits repeated rows. Solvability and the upper bound of six nonzero coefficients per row are unchanged.

**Why padding preserves the lower bound here.** A padding argument based only on solvability would be incomplete. New atoms might give the algorithm additional resources. Also, [`GridAtoms.translation_fixes`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/GridFamilies.lean#L75-L91) requires an equivalence that rules out a completely fixed atom. Thus this extension is not a direct invocation of the formal theorem.

Allow an extra finite set of passive atoms, each fixed by the full group, and assign them empty cells. Equivariance holds because the extra rows are identical for every twist and no coefficient relation uses a new atom. Locality holds for the same reason. The orbit estimate applies to every group action, including the enlarged action on nested sets. The two [atom-specific conclusions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/SmallOrbits.lean#L95-L114) used later remain true. A plane avoids a passive atom's empty cell, and every translation fixes that atom. For old atoms their proofs are unchanged. These are the only places where one needs to replace the stronger geometric assumptions. They feed the [atom case of the image construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Transfer/Image.lean#L33-L40) and the [locality check on pebbled relations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Transfer.lean#L208-L218).

The rest of the [prefix and orbit argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/LowerBound.lean#L52-L67) is uniform in the atom set. It bounds each orbit by one step's used set, regardless of the number of passive atoms. Thus a fixed program testing solvability needs more than $2^{\varepsilon m}$ active objects on both padded systems. The number of atoms is $O(N)$ and $m=\Theta(N^{1/3})$, so even after subtracting all atoms the bound on sets is $2^{\Omega(N^{1/3})}$. This establishes the exact-size extension independently of the Lean statement.

## The Turing input is longer

The [Turing comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L220-L243) writes the structure of size $s$ as the number $s$ and finite truth tables. The [tree encoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L17-L36) gives a pair one overhead bit, a Boolean one or three bits and [a unary index](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L95-L124) $i$ exactly $2i+1$ bits. A [finite function](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L160-L180) lists argument-value pairs, with a list node per pair and one terminal bit. In particular each tuple argument of arity $j$ is itself a table of $j$ indexed values. Its length at $x$ is $1+j^2+3j+2\sum_i x_i$. This averages $1+j^2+2j+js$ over nonempty tuple domains.

There are $a_1=q$ unary symbols and $a_2=q-1$ binary ones. If $D$ is the total number of true relation entries, the bit length is

$$
B=2s+3+\sum_{j=1}^2 a_j\left[a_j+2j+5+s^j(4+j^2+2j+js)\right]+2D.
$$

Indeed each relation's values add $s^j$ bits plus two per true entry. Its table adds a list terminator and two overhead bits per argument, in addition to the argument codes. The outer table lists the arity and the symbol index for each relation, plus its table. Summing unary index lengths over the $a_j$ symbols gives $a_j^2$ regardless of numbering.

On the grids $s=U+Q$ and $D=Q+J$, so the smallest binary cube above has a table code of **454,700,575 bits**. For fixed $q$, $B=\Theta(s^3)$. The grid lower bound expressed in this bit length is $2^{\Omega(B^{1/9})}$ active objects for choiceless programs on the underlying structures. This conversion does not assert an optimal bit-length exponent or a lower bound for ordinary Turing machines. The encoding is polynomially interconvertible with dense tables. [Gaussian elimination](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Gauss.lean#L119-L138) handles prime moduli and rejects malformed structures. The negative theorem extends to every modulus $q>1$.

[Checker](sizes.py) · [log](sizes.log). Run `python3 sizes.py`. It independently constructs grid incidences through side seven, serializes 16,682 small relation tables and tests all 16 twist patterns on the [disconnected example](Programs.md). No huge table is allocated.
