# Note 156 · Does the verifier need fixed projections?

**The verifier keeps its error bound even when the current point determines both queries and the operation.** This closes a second route by which the [restriction in the earlier review](../../v1-audit/156/Steps.md) might have affected [Theorems 1.1 and 1.2][intro]. The proof also preserves the exact number of ordinary binary gates when it converts a field computation to a decision circuit. I found no error in either main theorem.

[Definition 9.1][family] lets two query points and a choice of addition or multiplication depend on the current argument. [Lean][step] fixes two projections and an operation for each stage. The earlier example with the sum of three coordinates genuinely separates those rules with the same initial polynomial and one step. It concerns the domain of [Proposition 9.3][prop]. The [family used for the main results][actual] already has [fixed projections][square] at every step.

## Where the restriction might have mattered

The [learner][learn] succeeds for every point simultaneously. Substituting point-dependent queries therefore preserves the forward induction. Computing both points before issuing the queries preserves the round count. The [earlier tables][census] are filled at the sample points, independently of the final argument. The cost of computing the points is polynomial in the length and field size. The [field bound][size] makes this polynomial in the padding. The calculation runs inside the machine for the compressed language. It adds no gate to the copies of its decision circuit.

The [formal main proof][main] also needs to check a claimed answer **backwards** through the stages. Lean uses this verifier in the ordinary case, where the paper quotes a collapse theorem. In [Arthur’s test][paper], fix the message and the current point. Compute the endpoints and the operation before drawing a fresh scalar. If the claimed result is false and the local arithmetic check passes, at least one claimed endpoint value is false. The degree test places the entire claimed line in the space of polynomials of degree at most $D$. The true line also has degree at most $D$, and the two differ at an endpoint. They agree on at most $D$ of the $q$ scalars. This also covers coincident endpoints.

[Choice.lean](Choice.lean) allows all three decisions to depend on the point. The [extractor](extract.py) checks the pinned [line-test proof][line] twice, first in its original form and then with this rule. In particular, the point before step $i$ does not depend on the scalar for step $i$. The proof resamples that coordinate and sums the resulting bounds. The false-acceptance probability is at most $ID/q$, hence at most $1/3$ under $3ID\le q$. [Bridge.lean](Bridge.lean) also checks that the original steps give exactly the same points and verdicts in the two formulations.

The [actual verifier][accepts] checks the field-size inequality. Its independent blocks of $\kappa+1$ bits give exact uniform scalars in a field of size $2^{\kappa+1}$. The [field named by the witness][cap] is capped before the random choices. Only one suitable field per length is needed for honest witnesses. The [decision identity][decide] holds for every field, which is crucial for soundness against a witness naming a different field.

## What prevents false acceptance?

Here is an exact test with the earlier sum family. For $m\ge3$ take $f_0(x)=x_1$, $f_1(x)=\sum_j x_j$, and the degree bound $D=1$. Set $u=\sum_j x_j$. Use endpoints $(u,0,\ldots,0)$ and $(0,1,0,\ldots,0)$ and add the results. The second coordinate of an endpoint is invisible to the true first polynomial. The endpoints are computable as required. For $m=1,2$ one can use the earlier rule with second endpoint zero.

On input zero the true answer is zero. Submit $C_1=1$ and $C_0(x)=x_2$. These require only wires and constants. The local sum is one, the claimed line is $t\mapsto t$, and the true line is zero. Exactly one scalar passes the final test. Thus the $1/q$ bound is attained for every eligible field in this one-step example.

If **only** the line-degree test is deleted, use $C_0(x)=\mathbf 1[x_2=1]$. Testing the field bits for equality with a fixed string takes a linear number of binary gates. The local sum is still one. Now every scalar except one passes, giving $1-1/q$, the maximum possible since at least one endpoint must disagree. For $q\ge4$ this claimed line has at least two zeros and is nonzero at one, so the actual degree test rejects it for every scalar. These examples concern the one-step verifier on the broader family, without claiming they occur in the transition-matrix construction.

## Gate count and precision

The [paper][binary] uses arbitrary two-input gates. The [shared Lean definition][gate] allows arity at most two. The checked theorem `exactBudget` pads missing inputs at the same gate count, including nullary gates. It applies to all outputs together. The [empty-oracle conversion][empty] also preserves that count. The [different oracle prices](../../note-156/README.md) play no role here.

The [field circuit][field] has multiple output bits. In the [final step][final], zero is [all false][zero] and at least one bit of one is true. A Boolean input variable goes to every position set in the code of one, and false goes to all other positions. Constants are wired directly. Keeping any distinguishing output bit recovers the answer at the original gate budget. The check `outputGateCount` uses the actual projection and circuit definitions, with the field representation at a fixed length as a parameter. It needs no special choice of basis.

For integer gate counts, [taking the floor][floor] of a real bound is exact. The [length transfer][transfer] takes $2a<b<(2ak+\varepsilon)/k$ and uses the eventual size premise at $n=\lfloor m^b\rfloor$. These lengths tend to infinity. The logarithmic factor fits because $bk<2ak+\varepsilon$. For linear space $a=1$ this gives the requested $2k+\varepsilon$. If the two constants are charged separately, one can use half the positive slack first and absorb two additional gates. The lower bound with free constants already implies the lower bound with paid constants.

## Replay and limits

Use Lean 4.34.1 and the pinned upstream checkout. From its Note 17 directory, with Mathlib available as in the [upstream setup][setup], run

```sh
lake build Shared.Algebra.Codes.Defs Shared.Algebra.MvPolynomial.Basic \
  Shared.Algebra.Polynomial.Roots Shared.Probability.Basic Shared.Complexity.Boolean.Compose
lake env sh /path/to/crypto-notes-audit/audit-dec27/steps156/replay.sh /path/to/crypto-notes
```

The [runner](replay.sh) uses the five compiled shared modules and extracts the required source lemmas from the pinned Git object. It compares [13 Lean reports](expected.log). [The finite check](example.py) enumerates all 256 tables at $q=4$ and all affine or Boolean-valued tables at $q=16$, with [these counts](example.log). The sharp example, running-time argument and main-theorem comparison above are written deductions. The replay checks the mathematical verifier and gate transfers. It does not rebuild the Turing-machine implementation, the complete learner or the main theorems.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/intro.tex#L12-L29
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/sequence.tex#L7-L14
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Family.lean#L18-L50
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/sequence.tex#L36-L38
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Arithmetization/Computations.lean#L143-L166
[square]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Arithmetization/Squaring.lean#L89-L112
[learn]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Learning.lean#L131-L143
[census]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction/Circuits.lean#L26-L55
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction/Lengths.lean#L16-L39
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Main.lean#L36-L66
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/algebrization.tex#L22-L28
[line]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Protocol/LineTest.lean#L40-L130
[accepts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Protocol.lean#L110-L130
[cap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Protocol.lean#L147-L173
[decide]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Family.lean#L64-L71
[binary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/definitions.tex#L7-L15
[gate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L109-L115
[empty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/MerlinArthur.lean#L88-L101
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Family.lean#L52-L58
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Exponent.lean#L22-L39
[zero]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/Fields.lean#L21-L30
[floor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Definitions/Classes.lean#L17-L18
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Exponent.lean#L52-L98
[setup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L80-L109
