# Note 185 · Do repeated names change the bisection theorem?

**No main-theorem discrepancy found.** [Finding 48](../../scope-checks/README.md#note-185) gives a genuine row in the support in which 510 positions reduce to two effective bits. The construction allows repeated names and counts positions throughout. For the generator used by Theorem 1.1, fewer than one in 2^704 listed occurrences has a repeated replacement name or a replacement matching *any* original name in that row. The bound allows the original row to contain repeated names. Even removing all gadget edges of every such occurrence, retaining the vertices and original threshold, would preserve the stated bisection gap. This last robustness argument is an additional calculation, outside the published theorem.

Source revision [a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas). Lean references below are relative to the note's `lean/MinimumBisection/` directory.

## Why the published proof works

* Theorem 1.1 in `tex/intro.tex:12–18` and `Statements.lean:14–27` agree. The algorithm takes any one-output Boolean circuit, produces a simple graph of even order and an integer threshold in polynomial time, and separates an existential cheap bisection from a strict lower bound for **every** bisection. `Definitions.lean:19–59` uses ordinary equal-cardinality sides, counts crossing edges and defines cubic as degree exactly three. `Main.lean:19–38` supplies the imported algebraic PCP and obtains the unconditional reduction before invoking the P ≠ NP assumption for the approximation consequence.
* In the shared library's `Complexity/Definitions/{Netlist,Satisfiability}.lean:15–31,18–19`, a gate may be any two-input Boolean function, including negation by ignoring one input. Circuit satisfaction asks for an input giving output one. Separately, the parity complement test uses p and p+1 with right side one, pairing the honest labels into opposite bits. The zero-function case of the constraint test adds the matching correction bit. See `Parity/First.lean:30–34,51–79` and `Parity/FirstGap.lean:23–36`.
* `PCP.lean:22–43` requires every slot to be marginally uniform and every table in the unsatisfiable case to fail at least 2^-52 of the listed constraints. The proof uses a union bound on 11 slots, so joint independence of the slot names is unnecessary. With test weights (390,33,88,1)/512 the honest violation rate is α = 22/512. Soundness gives at least α + 2^-62 before substitution. See `Parity/First.lean:90–105` and `Parity/FirstGap.lean:130–174`.
* The proof distinguishes two possible collisions. Sampling fresh randomness per **position** differs from sampling once per **variable** only if the original row repeats a name. The proof charges a full failure on that event, bounded by 726/|F|⁴ ≤ 726/2^80 < 2^-63. It leaves soundness at least α + g, where g = 2^-63. New repetitions **after** substitution require no such charge. The honest sum identity holds pointwise for every allowed offset. See `Parity/First.lean:212–222`, `Parity/Scattering.lean:21–60`, `Parity/Cubes.lean:95–103` and `Parity.lean:19–44`.
* `tex/parity.tex:3–18` and `Equations.lean:18–51,72–84` allow repeats. The proof averages a sum over positional pairs, exactly the weighting needed for the gadget. It conditions on equation kind and bounds each distinct pair of positions before summing. See `Parity/Scattering.lean:85–160`, `Graphs/Cost.lean:51–78` and [finding 53](../../additional-checks/Pair-sampling.md). `Background/Explicit.lean:20–23` and `Graphs/Bisection.lean:104–120` yield deterministic enumeration of a nonempty multiset with the exact distribution, retaining multiplicities.
* `Graphs/Bisection.lean:65–101` treats both split cliques and whole cliques. The latter force balance and separated anchors. The separate cubic reduction in `Graphs/Cubic.lean:264–298` proves regularity, doubles the threshold, and rounds cuts of cost at most 4b. Higher costs already exceed the required bound.

## An independent bound on both kinds of collision

The actual construction chooses k = 5610, ε = g/2 = 2^-64 and j with k²·5/(2·2^j) ≤ ε. Thus 5610²·5·2^63 ≤ 2^j forces j ≥ 91 and |F| = 2^(2j). Quadratic Boolean functions on F⁴ include the linear ones, so the number Q of possible quadratic labels is at least |F|⁴ ≥ 2^728. See `Parity.lean:53–79`, `Parity/Quadratic.lean:88–92` and `Graphs/Bisection.lean:105`.

Fix the original row and all direction and scalar choices. A new position (i,c) consists of an original slot and a nonzero eight-bit corner. Its second coordinate is pᵢ + ∑ₐ cₐ Rᵢₐ. Each slot independently draws a uniform eight-tuple of quadratic functions. This independence is indexed by slot, so the argument also covers repeated original names. See `Parity/Cubes.lean:60–77`, `Parity/Scattering.lean:21–27` and `Parity/Tests.lean:17–23`.

* **Two replacements.** If the slots agree, distinct corners differ in at least one coefficient. If the slots differ, choose a nonzero coefficient in the first corner. In either case a random form has coefficient one on one side and zero on the other.
* **A replacement and an original.** Choose a nonzero coefficient in the replacement corner. The original label is fixed, even when it is the label of the slot currently being replaced. No assumption on equality or inequality of original names is needed.

After fixing all other forms, at most one choice of that form makes the second coordinates equal. Equality of the full names therefore has probability at most 1/Q in each comparison. There are at most 5610·5609/2 = 15,733,245 replacement pairs and 5610·22 = 123,420 comparisons against original positions. The combined count is at most 15,856,665 < 2^24. The union bound gives probability < 2^-704 even when events overlap. Averaging removes the conditioning. There is no restriction on identical rows at different indices.

**Why the listing preserves both tests.** The second test refers to original names, which the final list does not store explicitly. They are recoverable. Decode the variable numbering and the slot/corner indexing using the fixed bijections in `Parity.lean:61–65`, `Parity/Tests.lean:17–23` and `Parity/Cubes.lean:60–77`. In each slot add the three replacement names at corners e₀, e₁ and e₀+e₁ in the characteristic-two vector space. The linear offsets cancel and three copies of the original name sum to that name. This holds for the point and for the quadratic label. Thus both tests depend only on the output row, so any listing with that exact distribution has the same affected fraction, counted with multiplicity. The argument uses the construction’s fixed bijections. It does not require an efficient inverse from an unlabeled graph.

## Removing every affected row’s edges

Write J for the positive number of listed occurrences and h for honestCost. Each row of length n contributes at most n/2+1 auxiliary vertices of weight one. Each sends n edges to variable cliques and n to anchors. Repetition increases the edge multiplicity to the same clique, and the simple-graph construction realizes that multiplicity using separate vertices. See `Graphs/Gadget.lean:18–38`, `Graphs/Network.lean:20–49,78–89` and `Graphs/Cliques.lean:29–41,65–69`.

Remove all gadget edges of every row hit by either test in the constructed general graph. Each occurrence has its own auxiliary vertices. Even when several edges share a destination, the auxiliary endpoints distinguish occurrences. The final numbering is a graph isomorphism by `Background/Numbering.lean:29–37`. Retain all vertices, cliques and the threshold b = ⌊Jh⌋. Fewer than 2^25 edges per affected row disappear, so any bisection loses fewer than J/2^679 edges. A satisfiable witness remains balanced and cheap. For unsatisfiable circuits, the original lower bound is J(h+g/4) ≥ b+J/2^65 for every bisection. The intermediate estimate in `Graphs/Cost.lean:85–90` gives h ≤ 2806·5610+1 < 2^24−1. Consequently the new cut costs more than

    b + J(2^-65 − 2^-679) > b + J(2^24 − 1)/2^89 ≥ (1 + 2^-89)b.

This argument concerns deletions in the general graph. It makes no claim that deleting edges from an already cubic graph leaves it cubic.

## What the abstract conditions alone allow

The collision bound requires more than `Encodes` alone. Take rows (a,a), (b,b), (a,a,b,b) with equal weights, extending #53. Every row repeats. The centered pair sum vanishes on average for all four assignments. With all right sides zero the balanced assignment 01 satisfies every equation. With all right sides one, every assignment violates all three. Either case meets the corresponding per-instance conditions in `Encodes`. This example does not give a uniform circuit reduction. It explains why the extra deletion argument needs the actual generator. The published proof works even for abstract systems with repeats.

## Reproduction and open work

Run from this directory with Lean 4.34.1.

```sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Collisions.lean
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false AbstractRows.lean
```

Both passed. Saved outputs are `Collisions.log` and `AbstractRows.log`. The first file checks the coefficient choices for both tests, cancellation, recovery from three corners bit by bit, finite fiber counting, the combined comparison count and union bound, field size, gadget ceilings and gap arithmetic. The second exhausts the two-label example, with no axioms reported. These are standalone Std proofs. I checked the links to the source definitions by reading them. A full imported formalization would still need to instantiate the counting partition directly on the source's product distribution, identify the three corners under the source’s bijections and transfer both tests to the explicit listing, and prove the edge-deletion relation on its graph type. I did not rebuild the upstream project.
