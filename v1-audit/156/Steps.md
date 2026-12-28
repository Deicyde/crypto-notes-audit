# Note 156 · A family outside the formal Proposition 9.3

**A one-step family in the paper cannot be represented by the same two stages in Lean.** Even allowing extra stages, fewer than $\lceil\log_2 m\rceil$ steps give the wrong answer on exactly half the Boolean inputs. This is a difference in the domain of [Proposition 9.3][prop]. The [authors explicitly say][note] they impose the projection restriction. The [formal main proof][main] uses a family where every step has that special form.

## One step versus many

At each length $m\ge1$ use $M=m$, $I=D=1$ and the two polynomials
$$
f_0(x)=x_1,\qquad f_1(x)=x_1+\cdots+x_m.
$$
For every extension field in [Definition 9.1][family], calculate $u=\sum_j x_j$. Query $f_0$ at the vector with all coordinates $u$ and at the zero vector, and add the answers. The reduction runs in polynomial time and makes the two queries without seeing either answer. Thus all the conditions hold.

[Lean's step][step] chooses two lists of variables and constants and either addition or multiplication, fixed for the stage. For $m=3$ each computation starting from $f_0$ therefore ignores some input. At $000$ and at the unit vector on that coordinate its output is the same. The desired answers are zero and one.

In general, a stage reading at most $b$ coordinates becomes a function of at most $2b$ coordinates after a step. Each projected copy reads at most $b$ coordinates and the operation combines the two results. Thus after $d$ steps at most $2^d$ coordinates matter. If $2^d<m$, vary one unused coordinate with the others fixed. Exactly one value gives agreement with the sum. Hence the agreement fraction on the full field of order $q$ is exactly $1/q$. On the Boolean cube, each projection and operation preserves the two-element subfield, so the fraction there is exactly $1/2$.

The step count is sharp. After obtaining the sum of $b$ initial coordinates, use one copy unchanged and the other on the next $\min(b,m-b)$ coordinates with unused slots set to zero. This gives the sum of $\min(2b,m)$ coordinates. Starting at one, doubling reaches $m$ in $\lceil\log_2 m\rceil$ steps. The example fixes the initial function. Starting with the whole sum or adding stages changes the family. Its output already has a simple circuit of $m-1$ binary gates on bits.

## Does the discrepancy break the proof?

There are two separate checks.

1. **Full paper statement.** The [learning guarantee][learn] is simultaneous over all points of every earlier polynomial for one common choice of coins. Consequently the two points can depend on the current argument. The [paper algorithm][alg] already does this. The [stage induction][induction] still works with these points, even if the operation also depends on the current argument. For the [time and query bound][time], replace computing a projection by running the paper's point and operation algorithm. It takes polynomial time in $m,q$, and [the field bound][field] keeps that polynomial in the padding. Compute both points before using either learned value. Both calls can still be made in the same round. The tables at earlier stages are evaluated on the sample points, so [their counts][census] remain independent of the final input. Only the final count needs binary search. The two calculated points are internal to the nondeterministic computation. They add no fields to [the compressed input][length] and no gates to the [copies of the decision circuit][copies]. Thus the written argument covers the more general step. The [Lean statement][formal] alone does not supply it by direct instantiation.
2. **[Theorems 1.1 and 1.2][thms].** The [actual construction][actual] multiplies two entries of a transition matrix and sums over the intermediate configuration one bit at a time. The product selects blocks of coordinates. Each addition fixes one bit to zero or one. These are precisely the [fixed projections used in Lean][squaring]. No claim for the additional families is needed to obtain either main theorem. The [length transfer][transfer] fixes the language $U$ before the exponent. For each positive slack it chooses $b$ with $2a<b<(2ak+\varepsilon)/k$ and uses the eventual bound at lengths $\lfloor m^b\rfloor$ for all sufficiently large $m$. This only requires those lengths to tend to infinity. The [conclusions][end] keep the order “for each exponent, some language” and impose no promise on the inputs.

## Reproduction

With Lean 4.34.1 and the pinned Mathlib dependencies on the search path, run **bash replay.sh /path/to/crypto-notes**. The [script](replay.sh) extracts the pinned projection and step definitions, omitting the coding instance. [Steps.lean](Steps.lean) checks the paper's query identity, the support bound, uniqueness of agreement on each such line, and the induction for point-dependent queries conditional on the simultaneous learner and the circuit bound for the computed functions. Compare [the axiom report](Steps.log). The cost and dependency checks above are by hand. No full upstream rebuild was run.

[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Exponent.lean#L86-L98
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Main.lean#L74-L92
[thms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/intro.tex#L8-L29
[alg]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/sequence.tex#L46-L53
[note]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Family.lean#L4-L8
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/sequence.tex#L7-L14
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/sequence.tex#L36-L38
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Family.lean#L18-L49
[learn]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Learning.lean#L131-L145
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction/Algorithm.lean#L29-L58
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction/Algorithm.lean#L64-L78
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction/Lengths.lean#L23-L30
[census]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction/Circuits.lean#L26-L45
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction/Lengths.lean#L16-L21
[copies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/sequence.tex#L68-L78
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Arithmetization/Computations.lean#L145-L166
[squaring]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Arithmetization/Squaring.lean#L89-L112
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Main.lean#L36-L66
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction.lean#L15-L38
