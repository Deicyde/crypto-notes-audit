# Note 181 · One exchange must work at every missing period

**On a five-vertex graph, checking the missing periods separately accepts a map that no conjugacy induces.** The map preserves the positive cone in both directions. It even has a strictly positive matrix representative after a shift. The failure is a conflict between two permissible choices at periods two and four.

[Theorem 3.1][thm] survives. Both the [formal test][joint] and the [example program][code] use one common choice. The [matrix filter in finding 84](README.md) is a separate step. The joint test matters on an infinite mixing shift, within the theorem’s hypotheses.

Two further consequences follow from the same calculation. The finite index in [Corollary 3.2(a)][cor] reaches its upper bound of **12** here. Yet among all primitive matrices shift equivalent to this one, there is **only one conjugacy class**. A nonzero obstruction rules out a particular proposed map. The identity still works from this shift to itself.

## The graph and the conflicting tests

Number the vertices zero through four. Use a directed five-cycle with a loop at each of 0 and 1, and 5,401 parallel edges for the return from 4 to 0. Its adjacency matrix is

$$
 A=\begin{pmatrix}
 1&1&0&0&0\\
 0&1&1&0&0\\
 0&0&0&1&0\\
 0&0&0&0&1\\
 5401&0&0&0&0
 \end{pmatrix}.
$$

Any two vertices are joined by a walk of length eight, by waiting at zero. The two loops give two fixed points. Lengths two, three and four have no orbit of that least period. At every length $m\ge5$, traverse the cycle once and wait $m-5$ times at zero. There is only one return edge from 4 in that word, so it cannot be a repetition. These are all the missing periods, and the shift is [infinite mixing][mix].

Write the [residues][def] at the missing periods as a triple $(a,b,c)$ modulo $2,3,4$. Only the two fixed points can be exchanged in a way that affects these coordinates. The resulting change is $(1,0,2)$. Thus

$$
 \mathrm{Ob}=(\mathbb Z/2\times\mathbb Z/3\times\mathbb Z/4)/
 \langle(1,0,2)\rangle
 \simeq\mathbb Z/3\times\mathbb Z/4,\qquad
 (a,b,c)\longmapsto (b,c-2a).
$$

The map is onto and its kernel consists of zero and the displayed exchange. In particular $(0,0,2)$ fails. At period two we need an even number of exchanges. At period four we need an odd number. Each demand is easy to meet on its own.

## Does the conflicting triple come from a genuine order isomorphism?

Yes. Take the [signed step][step] $R=A-6I$, $S=A R^{-1}$. The [integer matrix in the log](coupled.log) satisfies $RS=SR=A$ and $S>0$ entrywise. On the [dimension module][module], row multiplication by $R$ defines an automorphism $\varphi$. It commutes with $A$ and its inverse there is $tS$, since $tA$ acts as the identity. The inverse preserves the cone. For the forward map we checked $A^{215}R>0$ by exact integer multiplication. The equal representative $t^{215} A^{215}R$ therefore preserves the cone too.

The [step numbers][number] of $\varphi$ are $(1,1,1)$. Below we check them independently. By [additivity][add], the sixth power has precisely $(0,0,2)$. Its class is nonzero, so [completeness][criterion] excludes a conjugacy inducing it. More generally, on powers $\varphi^j$ the separate tests pass exactly at multiples of six. The joint test passes exactly at multiples of twelve.

To see this even with the [matrix filter][filter], use $X=(A^{215}R)^6$ and $Y=S^6$. Both are strictly positive, commute with $A$ and have product $A^{1296}$ in either order. They pass both support tests. Using $X$ alone composes $\varphi^6$ with a power of the shift. This leaves the obstruction unchanged, since a shift is a conjugacy. Equivalently $t^{1290}X$ represents $\varphi^6$ itself.

## Independent count

The pinned [Python implementation][count] uses relative orders and signed binomial coefficients. Our [checker](coupled.py) enumerates individual parallel edges in smaller nonnegative matrices. It counts the least rotation of each primitive closed word. If shifting the image by $u$ places gives its least rotation, the contribution is $-u$. It counts inversions of the induced order on orbits of the shorter lengths separately, as in the [definition][turn].

| Modulus | Entries reduced modulo | Closed words | Orbits of that least period | Turn sum modulo the period | Inversions at shorter lengths | Final residue |
|---:|---:|---:|---:|---:|---|---:|
| 2 | 4 | 154 | 66 | 1 | 30 at length 1 | 1 |
| 3 | 9 | 27,893 | 9,282 | 1 | None needed | 1 |
| 4 | 8 with correction | 6,468,930 | 1,616,776 | 3 | 76,195 at length 2 and 186 at length 1 | 1 |

These word counts refer to the reduced steps. We checked totals against traces of powers. Here is why the smaller moduli work, using the [binomial polynomial lemma][poly].

* For modulus $m$, each term uses $\binom{x}{i}$ with $0\le i\le m$ for each matrix entry $x$. By Vandermonde's identity the reduction period $b$ works if $\binom bj$ is divisible by $m$ for $1\le j\le m$. This gives 4 and 9 in the first two rows.
* For $m=4$, the first three such coefficients for $b=8$ are multiples of four. Only degree four in one entry can cause a change. In the counting proof a term of that degree uses four different parallel edges at that entry. There are only four occurrences available on its side of the step, across one orbit or a pair of shorter orbits. All opposite edges must therefore run back between the same two vertices. Every such term already occurs in the one-by-one step on this pair.
* Subtract the sum of the scalar step numbers for all pairs $(R_{ij},S_{ji})$ from the full polynomial. Every remaining degree is at most three in each entry, so reduction modulo eight is valid for the difference. Restore the scalar terms at the original entries. We compute each scalar polynomial by finite differences on the grid $0,\ldots,4$ in each variable. The net correction in this example is zero modulo four.

The independent calculation and the upstream program agree on all three values. Even omitting the correction, the parity of the fourth residue is certain because $\binom84=70$ is even. Odd parity there and the nonzero third residue already force order twelve in the quotient.

## The two bounds in the corollary interact

Let $H$ be the image of the order automorphisms of $D_A$ in the obstruction group. Its size is the [index of the realizable subgroup][index]. Each primitive shift equivalent matrix $B$ admits an [order isomorphism][krieger] from $D_A$ to $D_B$. It has the same orbit counts, hence infinitely many periodic points. All choices of the isomorphism give exactly one coset of $H$, since they differ by precomposition with order automorphisms. If two targets give the same coset, choose maps with equal obstruction and [compose one with the inverse of the other][compose]. The result comes from a conjugacy. Conversely a conjugacy between the targets gives a map of class zero, preserving that coset. Therefore

$$
 \#\{\text{conjugacy classes in the primitive shift equivalence class}\}
 \cdot [\text{order automorphisms}:\text{realizable automorphisms}]
 \ \le\ |\mathrm{Ob}|.
$$

Here $(1,1,1)$ maps to $(1,3)$ in the quotient, which has order twelve. Thus $H$ is the entire group. In particular both numerical conclusions in the opening follow, including conjugacy for every primitive target in this shift equivalence class.

This happens for infinitely many examples. Replace 6 by any positive $u\equiv6\pmod{144}$ and 5,401 by $u^3(u-1)^2+1$. The rows of $S$ are integer polynomials in $u$. Indeed the first four rows of $(A-uI)S=A$ give $S_{i+1}=A_i+(u-A_{ii})S_i$. Substitution into the final row leaves coefficient one on $S_0$. All entries are positive by this recurrence, starting with the final row of $A$ plus the positive multiples of its other rows. The Perron eigenvalue exceeds $u$ since $RS=A$ and $S$ acts by a positive scalar on the positive Perron vector. By convergence of normalized powers of a primitive matrix, $A^n R$ is eventually strictly positive. The step entries are unchanged modulo 4, 9 and 16, sufficient periods for all three binomial calculations. The resulting shifts have different counts of orbits of length five.

## Replay and limits

Set SOURCE_ROOT to the pinned checkout. Run the following from this directory. Omitting the source path runs the independent calculation alone and skips the last log line.

~~~sh
python3 -B coupled.py "$SOURCE_ROOT/notes/000181-shift-conjugacy-decidable/code" | diff -u coupled.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Exchanges.lean | diff -u Exchanges.log -
~~~

[Lean](Exchanges.lean) verifies the exchange arithmetic, the powers that give false positives under the weaker test, and surjectivity in the quotient. See the [axiom log](Exchanges.log). The orbit calculation uses exact Python integers. The general deductions use the cited upstream theorems. This checks the distinction between the two tests without rebuilding the full formalization or constructing a conjugacy.

[thm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/missing.tex#L23-L31
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/missing.tex#L37-L47
[joint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/ObstructionGroup.lean#L29-L36
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/code/obstruction.py#L70-L77
[mix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Definitions.lean#L53-L58
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Definitions.lean#L128-L140
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Invariants.lean#L69-L86
[module]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Definitions.lean#L84-L105
[number]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Invariants.lean#L49-L67
[add]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Statements.lean#L84-L97
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Main.lean#L46-L50
[filter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Signs/Definitions.lean#L11-L20
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/code/obstruction.py#L25-L68
[turn]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Invariants.lean#L15-L43
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/obstruction.tex#L41-L55
[index]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/FinitelyManyClasses.lean#L44-L56
[krieger]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Main.lean#L73-L81
[compose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/FinitelyManyClasses.lean#L58-L72
