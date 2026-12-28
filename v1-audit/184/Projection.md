# Note 184 · Does renaming the symbols repair finding 111?

**No single renaming works for all proofs.** Take the circuit that returns its one input. The printed verifier accepts the constant table $(1,1,1,0)$ perfectly. Among all constant tables, the minimum rejection probability for the verifier constructed in Lean is exactly
$$
\frac{(1-1/q)^3}{8},\qquad q=4^j,\quad j\ge23.
$$
The displayed printed proof attains that minimum against Lean. Rearranging positions and applying any one permutation of the four-field symbols still leaves a constant table. Moreover, a table rejected by the Lean construction with probability at most $2^{-52}$ agrees with **any** fixed symbol on less than $2^{-43}$ of its positions.

This strengthens [finding 111](Shared.md) for a particular proof by removing the need to align names, positions or choices of basis. For a direct comparison of strings use the same field and cube dimension, giving the same number of positions. A position-dependent change of alphabet is outside the claim.

## A permitted circuit

The [netlist][net] may have zero gates and its output may be an input. Choosing the input to be one witnesses [satisfiability][sat]. There are no gates to convert to NAND. The [printed arithmetization][paper] now has just bit equations and an output equation. With every unknown equal to one, all vanish. In fact the extension gives zero **on the whole matrix space**. Substituting the constant one into the polynomial identity gives the linear extension by minors of the identically zero list of left sides. Therefore the constant witness $A=1$ and certificate $G=0$ satisfy the identity. The [eight tests][eight] all pass, including the degree tests.

The [formal equations][eq] include two additional named wires $b,c$ even though no gate reads them. They require values zero and one respectively. The [construction][build] uses $s=\lfloor\log_2(1+0+2)\rfloor+1=2$, with [injective names][names]. The off-diagonal coordinates and the final numbering of the table are [changes of coordinates][coords] that preserve the uniform law.

## Exact rejection on constant tables

The block space consists of **all** symmetric two-by-two matrices. To see this, the [generators][space] include the two diagonal matrix units. Apply the [square code property][square] with its [stated constant][code] to each coordinate square. Each is nonzero on a basis vector, so each coordinate is zero with probability at most $4/(2^j-1)$. The sum of these bounds is less than one. Some generating vector therefore has both coordinates nonzero, giving the missing off-diagonal direction. In Lean's coordinates the two off-diagonal entries are identical nonzero functions of the generator index. Their span has dimension one, giving the same three coordinates by [independence and spanning][basis].

Write a uniform block as
$$
M=\begin{pmatrix}X&Z\\ Z&Y\end{pmatrix}.
$$
A linear combination of [principal minors][minors] has the form $a+bX+cY+d(XY+Z^2)$. It is either constant or exactly uniform over the field. If $d\ne0$, condition on $X,Y$ and use that squaring is bijective in this finite field of characteristic two. Otherwise use a nonzero linear coefficient. Consequently a nonzero combination is nonzero with probability at least $1-1/q$.

On three independent blocks a nonzero combination of products of these minors is nonzero with probability at least $(1-1/q)^3$. Indeed, fix the last block at a value making the remaining function nonzero. By induction that slice is nonzero on at least a fraction $(1-1/q)^2$ of pairs. For each such pair, restore the random last block and apply the one-block bound. The same argument starts the induction. Principal minors of the block-diagonal matrix factor in exactly this way.

For any constant table, unequal first three entries fail a consistency test with certainty, and a nonzero fourth entry fails additivity with certainty. Either costs at least $1/8$ overall. Otherwise write the symbol as $(r,r,r,0)$. Only [vanishing][tests] can fail. Its left side is a combination of the three-block products above, taking values $-r$ and $1-r$ at the [constant-wire triples][corner]. It cannot vanish identically. This proves the lower bound.

For $r=1$ the only false equation is the zero wire's. Thus the left side equals the product $L_b(M_1)L_b(M_2)L_b(M_3)$ of the three extensions of the indicator of corner $b$. Each is nonconstant by its values at the corners, so all three are nonzero with probability exactly $(1-1/q)^3$. This proves attainability. The calculation uses the actual uniform list of constraints, before the separate fair-coin conversion.

## Near-perfect proofs cannot concentrate on one symbol

Let $\delta=2^{-49}$. Since the tests have equal weight, their eight individual rejection probabilities **sum** to at most $\delta$. By [decoding][decode] and the [identity argument](Shared.md), the repaired witness $A$ is of degree at most nine in at least $7/8$ of the directions and agrees with the first component at all but a fraction $2^{-17}$ of positions. The identity forces $A(b)=0$ and $A(c)=1$. Hence $A$ is nonconstant and the [distance estimate][distance] gives $\Pr[A(M)=r]\le18/q$ for every $r$.

We can reduce the error from $2^{-17}$ to $14\delta$ for each of the first three components. Here are the details.

1. Let $B(M)$ be a most frequent first component given first block $M$. For the first component the error relative to $B$ is at most the rejection probability $c_1$ of the first consistency test, by the [plurality inequality][plurality]. For component $i=2,3$ the error is at most $c_i+c_1$ by comparing to an independent first component with that block. Thus all three errors are at most $\delta$. In particular $e=\Pr[B(M)\ne A(M)]\le 2^{-17}+\delta$.
2. The [degree test][degree] on $B$ rejects with probability at most $11\delta$. Replacing the first component with $B$ changes the answer only if one of the eleven queried first components is wrong. Each position is uniform. If the original degree rejection was $r_1$, the total is at most $r_1+11c_1\le11\delta$.
3. Start the test on $B$ at a point of disagreement with $A$ and choose a direction good for $A$. This event has probability at least $7e/8$. Unless a sampled neighbor is also in the disagreement set, interpolation returns $A$ at the starting point and the test rejects. Each offset is marginally uniform nonzero and independent of the direction. By the [mixing bound][mix] applied to the disagreement indicator, the unconditional probability that both the start and this neighbor are in that set is at most $e^2+\eta e$, with $\eta=2^{-20}$ by the [field bound][field]. This upper bound uses all directions, so there is no conditioning loss.
4. A union bound over the ten neighbors gives $e(7/8-10(e+\eta))\le11\delta$. The preliminary bound on $e$ makes the factor in parentheses greater than $11/13$. Hence $e<13\delta$. Combining with step 1 gives the claimed $14\delta$.

A uniform position has three independent uniform matrix blocks. Thus the probability of seeing any particular four-field symbol is at most
$$
(18/q)^3+42\delta<2^{-43}.
$$
For the [honest proof built from minors][honest], $A$ itself has the one-block form above, so the first three entries are exactly uniform and independent. For those proofs the corresponding upper bound is $q^{-3}$.

## Impact and checks

The [formal theorem][formal] and [Note 185's interface][use] require an accepting proof for the particular system produced. Neither calls for turning the printed proof into one for the other system by renaming symbols. The formal system supplies its own witness. This is evidence about the constructions and does not invalidate either result.

[Python](projection.py) checks every one-block minor combination over the four-element field and every possible naming of the four corners. For each naming it computes the nonzero counts for all constant values $r$ over all 262,144 block triples. This small field tests the algebra only. It is too small for the actual degree test. The final comparisons use exact rationals at $j=23$, the worst permitted field size for those inequalities. Compare [the output](projection.log) with the result of running **python3 -B projection.py**. The proof in general is by hand.

[net]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Netlist.lean#L15-L43
[sat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Satisfiability.lean#L18-L19
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L36
[eight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L38-L51
[eq]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L27-L58
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Construction.lean#L56-L84
[names]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/PolyTime.lean#L18-L29
[coords]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/System.lean#L72-L103
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L32-L51
[square]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Curve/SquareCode.lean#L11-L21
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Minors/Space.lean#L38-L56
[minors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L53-L60
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L85-L110
[corner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L65-L84
[decode]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Decoding.lean#L70-L85
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L7-L16
[plurality]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/directions.tex#L9-L13
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L18-L25
[mix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/directions.tex#L36-L49
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/System.lean#L41-L48
[honest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L120-L139
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Statements.lean#L29-L40
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/PCP.lean#L22-L43
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Curve/Code.lean#L43-L46
