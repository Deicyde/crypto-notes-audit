# Note 185 · Which pairs get equal weight?

**A random equation can give a perfectly uniform pair while two balanced cuts have very different costs.** The difference comes from how many pairs each equation contributes. An equation with two positions contains one pair. An equation with four positions contains six.

The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/gadget.tex#L31-L35) describes choosing two variables of a random equation and then reasons about the number of pairs separated by a cut. There are two natural ways to sample.

1. Choose a uniformly random occurrence of an equation. Then choose two distinct positions uniformly in that equation.
2. Pool all pairs of positions from all equation occurrences and choose one pair uniformly.

The first rule weights equations equally. The second gives an equation with n positions weight proportional to n(n−1)/2. They coincide for equations of a fixed length. [Proposition 7.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L3-L18) permits variable lengths, repeated variables and repeated equations. Its actual formula and [Lean's PairsMix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Equations.lean#L37-L51) average a **sum** over pairs inside each equation. At zero error and for a balanced assignment this means that half of the pooled pairs are separated. The formal condition also covers unbalanced assignments.

## A three-equation example

Take two variables numbered 0 and 1. Each tuple below lists positions in an equation whose right-hand side is zero. Give each row probability 1/3. A balanced assignment gives the two variables different values.

| Tuple | Total pairs | Separated pairs | Fraction separated |
|---|---:|---:|---:|
| (0, 0) | 1 | 0 | 0 |
| (1, 1) | 1 | 0 | 0 |
| (0, 0, 1, 1) | 6 | 4 | 2/3 |

Picking an equation first gives **2/9**. Pooling the pairs gives **4/8 = 1/2**. The formal mixing error is zero for every assignment. For either balanced assignment the three signed pair sums are 1, 1 and −2. For either constant assignment each centered term vanishes. All three equations are satisfied. These data even meet the [conditions for a single satisfiable instance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Equations.lean#L72-L78) at zero mixing error.

## The reverse implication also fails

Use four labels 0, 1, 2, 3. Divide them into groups {0,1} and {2,3}. Make a list of 32 rows as follows.

- Include (i,i) once for each label.
- Include each ordered pair of labels from opposite groups twice.
- Include the six distinct permutations of (0,0,1,1) and the six of (2,2,3,3) once each.

Give each row both possible right-hand sides. This makes 64 equation occurrences. Exactly half are violated by any assignment. Choose an equation first and then a pair of positions i < j. Every ordered label pair has probability 1/16. In particular, every balanced assignment separates a sampled pair with probability 1/2.

The [paper's cost formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/gadget.tex#L17-L21) adds half the separated-pair count and half the violation indicator to a fixed term. [Lean's identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Gadget.lean#L107-L114) gives the same differences. Reading assignment bits in label order gives the following exact averages.

| Assignment | Separation probability, equation first | Separated pairs per equation | Violation rate |
|---|---:|---:|---:|
| 0011 | 1/2 | 1/2 | 1/2 |
| 0101 | 1/2 | 7/4 | 1/2 |

The average cost changes by **(7/4 − 1/2)/2 = 5/8**, even though the equation-first error is zero. This isolates the missing weighting assumption in the informal explanation.

## Matching the paper's lengths and frequencies

The discrepancy survives with exactly the published distribution of row lengths. The [four original types](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L40-L51) have lengths 4, 2, 2 and 22. The [second system](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L121-L124) multiplies each length by 255. See the [formal weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/First.lean#L90-L102) and [length calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L23-L34).

Here is a synthetic distribution on the same four labels. Write each label as twice a group bit plus an independent fair low bit. Take an independent fair right-hand side. All weights are rational, so this defines a finite multiset after clearing denominators.

| Length | Probability | Group bits |
|---|---:|---|
| 510 | 121/512 | Randomly permute 255 zeros and 255 ones. |
| 1,020 | 390/512 | Draw independent fair bits. |
| 5,610 | 1/512 | With probability p use one fair bit for the whole row. Otherwise draw independent fair bits. |

For a pair of distinct positions, the probability of the same group minus the probability of different groups is −1/509, 0 and p respectively. Take p = 121/509. Those differences cancel when choosing an equation first. Symmetry and the independent low bits give each ordered label pair probability 1/16.

Let C(n) = n(n−1)/2. Assignment 0011 reads the group bit and 0101 reads the low bit. The average cost of 0101 minus that of 0011 is

**p × (C(5610) − C(510)) / 2048 = 944008725/521216 ≈ 1,811.17 per equation.**

Conversely, take p = 11/5609. The pair counts now exactly cancel the biases in the aggregate. The formal error is zero across all 16 assignments, while equation-first separation for 0011 exceeds 1/2 by 336545/1461750272. The script also checks a separate example at lengths 5,610 and 5,608 to show that even nearly equal lengths can differ. That second length is outside the specific construction.

**Scope.** Only the length distribution in the table matches the paper's generator. The labels and right-hand sides are synthetic. The actual [proof conditions on equation type](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L134-L142) and obtains a stronger correlation bound for fixed positions. The [formal construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Scattering.lean#L85-L89) does this too. The [cost calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cost.lean#L54-L66) uses the correct sum. These examples leave the hardness result intact. The overview could state the sum directly or explicitly give each equation weight proportional to its number of pairs when discussing balanced separation.

[Exact rational checks](pair_sampling.py) · [Saved output](pair_sampling.log) · [Run the checks](README.md)
