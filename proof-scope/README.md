# Seven checks of mathematical proof scope

Three places where the wording needs care, two follow-ups to earlier findings, and two checks where the apparent gap closes. We found no contradiction to the formal main theorems in these seven notes. Each general argument below is a written deduction with selected machine checks.

## Which distinctions affect the proof?

| Note | What we tested | Consequence |
|---|---|---|
| [219 · Polyhedron diameter](Geometry.md) | Does a unique optimum force a standard simplex pivot rule to reach it? | The optimum can be one edge away while six pivots return the algorithm to its initial basis. The proof uses strictly improving geometric moves. |
| [217 · Cube slicing](Influence.md) | Does the expected sum of exponents always equal the degree of the product? | Constant forms are permitted in Lean, so even the ordinary degree can be zero. The upper bound used by the proof remains true. This differs from reducing the degree on Boolean inputs. |
| [218 · Cube covers](FullRows.md#5-checks-and-the-one-small-wording-discrepancy) | Does inserting the sum equation always add a redundant third plane? | With one variable the equation is already present. The statement about nonessentiality requires at least two variables. |
| [142 · Four-sphere recognition](Promises.md) | Can finding 6 undermine the four-dimensional reduction? | No. The reduction survives even when every fundamental group in its output has only trivial finite quotients. |
| [215 · Graph flows](Flows215.md) | Does finding 25 affect a conversion to an integer flow? | The empty assignment at bounds 0 and 1 never enters the applications. |
| [194 · Wall’s D(2) problem](Wall.md) | Could the type of coefficients or size of a target space hide an exception? | A universal quotient captures the cocycles, and a finite subcomplex captures the obstruction. |
| [214 · List 1-2-3](Graph214.md) | Can the simpler permanent criterion justify all the graphs in the statement? | A three-edge path already shows why the stronger counting argument used in the proof is needed. |

## Quantitative results from the checks

* [Polyhedra](Costs.md) give a concrete warning about rounding. The first crossover against Todd's bound reverses at the next exponent. A [different choice within the proof](Rounds.md) also lowers the uniform leading coefficient from about 24.495 to below 14.316.
* In [the slicing proof](Influence.md), two families agree on every vertex sign and every sliced edge. The expected total influence differs by a logarithmic factor under the same exponent law. [Optimizing that law](Exponents.md) gives an exact conditional minimum and a second-order asymptotic for the unconditional sum.
* For [an optimal essential cover](FullRows.md) in even dimension, at most two hyperplanes can use every coordinate. Every proper subset of the rows admits a nonzero permanent of full row size, in either parity.
* In [the graph weighting theorem](Graph214.md), one specified edge per connected component may have a two-value list. The sole exception is the middle edge of a three-edge path when initial vertex weights are allowed.
* [Counting odd-degree vertices](Odd215.md) improves the circular-flow estimate in a finite range. It yields a five-flow through twenty odd-degree vertices in bridgeless graphs and restricted cases of the planar homomorphism bound.

These results describe the cited arguments and their scope. No claim of priority or resolution of a general open problem is intended.

## Reproduction

Run `bash check.sh` from this directory or its extracted archive with Python 3.11 or later, Bash and Lean 4.34.1 available through elan. It verifies the hashes, then compares every run against its expected log. Python uses only the standard library.

| Files | What they establish |
|---|---|
| [Diagonal.lean](Diagonal.lean) | Abstract diagonal argument with the program hypotheses explicit |
| [graph214.py](graph214.py) | Graph counts and exact certificates on small graphs |
| [Odd215.lean](Odd215.lean) and [odd215_check.py](odd215_check.py) | Integral cut estimates and finite graph tests. The extra component argument at twenty is written out in the report. |
| [influence.py](influence.py) and [exponents.py](exponents.py) | Cube enumeration, binomial sums, exact distribution and boundary costs |
| [profiles.py](profiles.py) | Hyperplane supports and traces, row spaces and explicit covers |
| [pivots.py](pivots.py), [costs.py](costs.py), [rounds.py](rounds.py) and [Potential.lean](Potential.lean) | Exact simplex cycle, graph distances, finite cost comparisons and the modified averaging step |

The topology discussion in note 194 is a source review. The standalone Lean files do not rebuild upstream Mathlib. The numerical tests check specific identities and examples. The reports distinguish these checks from their general mathematical proofs.
