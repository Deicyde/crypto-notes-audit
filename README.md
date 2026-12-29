# Crypto Notes specification audit

**[Read the seven main findings on GitHub Pages](https://deicyde.github.io/crypto-notes-audit/)**

An independent, AI-assisted review of the Lean specifications in [anthropics/crypto-notes at `a9d52cd`](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9), dated December 22, 2026. The review asks whether the formal statements capture what the papers and standards say.

**[Proof records for the remaining 30 projects](coverage-30/README.md)** · [Look up the 40 entries the guides omit by name](coverage-30/Lookup.md) · [Reproduction log](coverage-30/check.log)

We located a statement and a proof declaration for all 474 named results across these 30 projects. [Note 35](coverage-30/035/Review.md) gives a naming rule that misses one registered proof. [Note 117](coverage-30/117/Review.md) explicitly excludes two printed results and describes replacements. This review checks what readers can trace in the published records. The 30 projects still lack a substantive main-theorem review.

**[Earlier follow-up on 130 projects](followup-130/README.md)** · [Proof and statement imports](followup-130/Visibility.md) · [Reproduction log](followup-130/verify.log)

The first follow-up included 100 project-specific checks and import checks alone for the 30 projects covered above. In [Note 90](followup-130/090/Review.md), replacing every grader’s nonempty name answer with a deliberately incorrect name leaves the formal data identical. In [Note 126](followup-130/126/Review.md), shortening the auction by two messages attains the lower bound for two or more prices.

**[Read the v1.0 main-theorem report · 28 December 2026](REPORT-v1.0.md)** · [Impact of all 111 observations](v1-audit/IMPACT.md) · [Investigation log](v1-audit/README.md)

We found no counterexample to a main conclusion under its stated assumptions. The [zero-space example](v1-audit/163/Review.md) shows why a printed simulation estimate needs a minimum charge. The lower bound survives. The v1.0 review covered 74 of 204 registered projects and closed early.

**[Comparison with Symbolic Software’s review](symbolic-comparison/README.md)** · [Record-by-record evidence](symbolic-comparison/evidence.md) · [Reproduce the count](symbolic-comparison/recount.py)

In Note 90, at least one grader reported recalling the outcome of 70 of 82 proposals labeled broken. Both reported recall on 60. Of 18 competition entries flagged by the study’s rule, 13 had two yes answers and five had a yes and an unclear answer.

**[Final specification report · 27 December 2026](FINAL-REPORT.md)** · [93 decisions](final-review/REGISTER.md) · [Reproduce the checks](final-review/README.md)

**Goldreich’s full Note 18 project passed.** The [main theorem](final-review/note18.log#L42), all four groups and the [final coverage check](final-review/note18.log#L214) passed on Linux. The theorem is conditional. The result verifies the implication and leaves its starting assumption open. The specification review found no counterexample to a main theorem.

[December 27 theorem rechecks](audit-dec27/README.md) · **[Browse all 111 findings](FINDINGS.md)** · [Five new comparisons](model-examples/README.md) · [Earlier examples](theorem-examples/README.md) · [Follow-up review](follow-up/Further-review.md)

**[Finding 13 · The general machine misses the faster guarantee](v1-audit/178/Padding.md)**. For two graphs with 1,024 vertices and no edges, the general construction in Note 178 takes over $2^{102}$ steps just to prepare the input. The restricted proof uses a different machine. [Even without that preparation, an internal group calculation can exceed the faster bound.](v1-audit/178/Probe.md) Both stated existence results survive.

[Finding 111 in Note 184](v1-audit/184/Shared.md) shows that the printed and formal verifiers need different proof tables. On the same satisfiable NAND circuit with aligned coordinates, even tables that meet the published error threshold for their own verifier must differ on over 99.9984% of positions. Each construction still supplies a valid proof. [Following the discrepancy into Note 185](v1-audit/185/Counts.md), we found a printed optimal cut that differs from every qualifying formal cut on almost half the variable cliques. Each graph comes with its own valid threshold. [A different way of writing the same printed equation can equalize the thresholds and optimum values](audit-dec27/recheck185/Degrees.md) while [the bisections still disagree under a large class of relabelings.](audit-dec27/recheck185/README.md)

[Findings 108–110](FINDINGS.md) cover the [starting histogram in Note 201](v1-audit/201/Sampled.md), the [error estimate in Note 205](v1-audit/205/Radius.md) and the [per-bit factor in Note 207](v1-audit/207/Arch.md). All three formal bounds survive these checks. [The sampling recheck](audit-dec27/hist201/README.md) shows that the informal feasibility claim in Note 201 holds with high probability. The obstacle in finding 108 concerns simultaneous accuracy in every surviving bin.

[Finding 107 in Note 195](v1-audit/195/Bridges.md) explains how a function constant on every row can produce a row of degree 15. The formal theorem accounts for the increase. In [Note 211](v1-audit/211/Lifts.md) every saved outcome can be impossible under the paper’s construction while still passing Lean’s family conditions. The proof uses those conditions in a direction that remains valid.

[Finding 105 in Note 150](v1-audit/150/README.md) shows that two explicit polynomials disagree on almost half the inputs however the variables are reordered. [Finding 106 in Note 158](v1-audit/158/README.md) identifies the exact length where a particular circuit encoding starts to fit. Both main results survive.

[Finding 103 in Note 163](v1-audit/163/README.md) shows why the simulation proof adds one to the space budget. For two valid 688-bit SAT instances, a Turing machine can distinguish the answers with zero charged work space. Every RAM needs at least 10 bits under the paper’s space measure. The lower bound survives. [Findings 101 and 102](v1-audit/152/README.md) compare the elementary formula constructions in Appendix B of Note 152. [Finding 104](v1-audit/175/README.md) concerns conflicting values for one variable in a separate corollary.

[Finding 99 in Note 187](v1-audit/187/README.md) shows why the formal solver cannot achieve exact linear time. It reads one bit per instruction and needs at least order n log n bit reads for constant success. All the strict exponent conclusions survive. [Finding 98](v1-audit/162/README.md) tracks an intermediate difference that cancels in a RAM simulation. [Finding 100](v1-audit/190/README.md) checks what happens when a network in a group proof is run backwards.

[Finding 97 in Note 168](v1-audit/168/README.md) shows that one extra bit can change the cost of finding the sink. On 70 cubes, one query to Lean’s objective finds it with certainty. Even a quantum algorithm needs two queries to the paper’s objective for a two-thirds chance. The theorem still holds because its proof covers both choices of objective on the hard distribution.

[Finding 96 in Note 203](v1-audit/203/README.md) gives a family where the edge count grows linearly in the girth parameter. The comment above the Lean statement suggests exponential growth. The paper excludes this family, and the exact inequalities hold throughout it.

[Finding 95 in Note 184](v1-audit/184/README.md) shows that sampling a constraint with a bounded number of fair bits must change the rejection probability on a particular proof. A sharper calculation still gives more than twice the stated rejection guarantee on every no-instance. [Lean checks the arithmetic](v1-audit/184/Gap.lean).

[Finding 94 in Note 183](v1-audit/183/Greedy.md) separates the paper’s coloring from the first-fit procedure in the Lean proof. At one input size, every ordering forces at least 60,687 batches the paper’s coloring forbids. Both procedures keep the cross pairs needed for correct clique counts.

[Finding 93 in Note 173](v1-audit/173/README.md) concerns extra variables that turn into extra clauses in the next round. The [relative difference in clause counts](v1-audit/173/Growth.md) grows without bound as the depth increases. Substituting variables transfers the proof bounds between the two families.

The [note 173 renaming check](theorem-examples/README.md#note-173--repeating-a-clause-changes-size) accepts both one and 1,000 copies of a clause. The measured size rises from 3 to 3,000 literal occurrences. [Lean checks for finding 34](finding-34/README.md) show why this leaves the exponential proof lower bound intact. In [note 162](theorem-impact/162/README.md), the same length test takes one instruction in one model and is impossible at the same width in two other layouts. In [note 185](theorem-impact/185/README.md), a bound on repeated names shows how much of the graph can be removed while preserving the bisection gap. The index separates these examples from disclosed modeling choices, wording issues and test reporting. No main theorem has been disproved.

**[Processor test audit](note-015/Processor-review.md)** · [Note 172 review](note-172/Note-172-review.md) · [Main theorem review](main-theorems/Main-theorem-review.md) · [Original specification review](Specification-review.md) · [Reproduce the checks](REPRODUCING.md)

## Finding 62 and the exact four-fiber cutoff

In the 64-element example, arbitrary values on [four whole fibers](fiber-sums/Sum.md) extend at degree 16 from level four onward. [A fifth fiber can force a contradiction](fiber-sums/README.md). The paper requires one. The [new bound on the limit](fiber-sums/Limit.md) uses a separate calculation at level four.

[Reproduce the checks](fiber-sums/README.md#reproduction) · [Download the evidence](Fiber-sums.zip)

## Finding 55 under the original normality requirement

[A regular 4,096-sheet cover](normal-chains/Normal.md) matches the irregular example at every congruence level. Its construction gives new limits for normal chains. [A separate substitution](normal-chains/Two.md) preserves every normalized nullity while reducing the free group in the main example to two generators, the smallest possible rank.

[Reproduce the checks](normal-chains/README.md#reproduction) · [Download the evidence](Normal-chains.zip)

## Two graphs that agree through five steps and have different ranks

[Both graphs](cubic-ranks/README.md) have 1,176 vertices and stay connected after any two vertex deletions. Their ranks differ by two over every field. [The general argument](cubic-ranks/AllPrimes.md) gives equal local counts through growing radii with different limiting normalized ranks in every positive characteristic at once.

[Reproduce the checks](cubic-ranks/README.md#reproduction) · [Download the evidence](Cubic-ranks.zip)

## Findings 55 and 62 at every trace level

[Every solution pulls back from the original cover](trace-81/README.md) at the degree in Note 195, including the remaining 81-element field. [The first degree that changes the answer](trace-81/Sharp.md) is 21 there at levels four and higher. The paper uses 18. The [dimension calculation](trace-81/Duality.md) distinguishes extra solutions at finite levels from a positive limit after normalization.

[Reproduce the checks](trace-81/README.md#reproduction) · [Download the evidence](Trace-81.zip)

## Can a correct QBF solver give the wrong answer on every reduced input?

[Yes, if correctness is required only on the restricted formulas in note 160’s remark.](note-160-strict/README.md) The original Lean construction misses that entire family. Preserving its table condition on every assignment can require a clause with at least 15,552 distinct variables. A [new Lean reduction](note-160-strict/StrictBound.lean) proves the restricted lower bound with fresh variables and clauses of at most three literals. [It remains hard](note-160-strict/README.md#a-solver-can-ignore-almost-all-lengths) even if a multitape machine only has to print the right first bit on promised inputs of lengths $2^j+11$ and never has to halt.

## How far must a machine read to find a 21-bit proof?

[Four unit clauses](note-174-automation/README.md) force a correct proof writer to reach the fourth bit from the end of an arbitrarily long tape. Counting proof lines in place of proof bits preserves note 174’s automation result. Counting only input literals loses the cost of reading variable names. [Normalization restores the equivalence with P = NP](note-174-automation/Equivalence.lean).

## How much of the proof-search bound survives a change of encoding?

[Five Lean modules](note-174-bits/README.md) check the reduction in note 174, including the 93-bit example from finding 71. Renaming variables before running the reduction repairs its cost on binary input. Counting output bits reverses one inequality at exponent 1/100. A different table size restores the exponent, and the full calculation includes the cost of printing the proof threshold.

## Findings 56 and 61 under the original sampler

[The exact grid coefficient](tensor-rank/Grid.md) explains why the intermediate size condition matters. [The entropy discrepancy](tensor-rank/Sharp.md) persists after averaging over genuine samples. A separate [written argument](tensor-rank/Exponent.md) improves the all-fields rank factor to $16^k$.

[Reproduce the checks](tensor-rank/README.md#reproduction) · [Download the evidence](Tensor-rank.zip)

## Finding 57 reaches an essential circuit wire

[The printed rule deletes every positive row at this wire](circuit-rows/Generated.md), while the formal rule keeps nearly all of them. The [absolute effect](circuit-rows/Mass.md) stays below the proof’s budget. [A sharper bound](circuit-rows/Copies.md) works under both conventions and separates the original game from a modified one.

[Reproduce the checks](circuit-rows/README.md#reproduction) · [Download the evidence](Circuit-rows.zip)

## Findings 55 and 62 on the original grid matrix

[The 4,096-sheet cover](grid-covers/Covers.md) has exactly 577 independent solutions. The estimate survives the broader scope. A [separate interval theorem](grid-covers/Towers.md) shows why regularity over the original base still matters. [Exact identities](grid-covers/Exact.md) also strengthen the limits on the actual normal chains at the main parameters.

[Reproduce the checks](grid-covers/README.md#reproduction) · [Download the evidence](Grid-covers.zip)

## Finding 34 and the dependence of proof depth on the rules

[The Lean certificate](frege-depth/Frege.md) rules out one common depth allowance across all complete systems on a fixed family of inputs, even with eight rules, independent variable renamings and repeated clauses. It also locates a sharp one-layer transition for an explicit family of systems. The published theorem allows the required dependence.

[Reproduce the checks](frege-depth/README.md#reproduction) · [Download the evidence](Frege-depth.zip)

## Findings 16 and 19 after repairing the statements

[Five Lean checks](verifier-width/README.md) cover argument fit, timing and automata with invalid IDs. [Either verifier can require the wider word](verifier-width/PowerOnly.md) if fit is dropped. A [sharp example](verifier-width/Endpoints.md) recognizes the final deadline using the array length after the time word wraps.

[Reproduce the checks](verifier-width/README.md#reproduction) · [Download the evidence](Verifier-width.zip)

## Five instructions at one width, no polynomial time at the other

[Two computable word widths](note-160-layout/README.md) differ by at most one bit and only at some powers of two. One lets a fixed program solve a constructed problem in five steps. The work lies in choosing the width. The ordinary width admits no polynomial-time solution.

This follow-up to [finding 73](note-160/README.md) also resolves the QBF question. [The lower bound survives](note-160-layout/QBF.md) even with uncomputable width and packing rules, on a family of closed formulas where the fraction of bits that can vary tends to zero.

## A sharp degree change in the pigeonhole proof

[Finding 91](pigeonhole/Locality.md) recovers the printed degree with a checked Lean lemma. [An ordinary grid and its split version](pigeonhole/Planar.md) have the same required minor but need different degrees. A [separate extension](pigeonhole/Gates.md) counts just the distinct binary AND and OR gates and tests how much rule size matters.

[Reproduce the checks](pigeonhole/README.md#reproduction) · [Download the evidence](Pigeonhole.zip)

## Extra vertices cannot reduce the optimal parity gadget cost

[The unrestricted proof](cut-projections/Projection.md) removes the minimum-vertex assumption from the earlier bound in Note 185. For 5,610 variables and right side one, 3,931,208 is the smallest possible all-zero cost in any finite undirected network with the same exact cost differences. The proof also covers a broader family of symmetric costs.

[Reproduce the checks](cut-projections/README.md#reproduction) · [Download the evidence](Cut-projections.zip)

## Finding 58 on actual tree messages

[The round tests](tree-messages/Normalization.md) can disagree on lower-bound certificates even with the exact first input. The theorem survives. A [new written construction](tree-messages/README.md) gives the same 0.1202 cut coefficient at graph order $2^{1130}$ instead of $2^{525000}$. Its input radius is 858. [Matching all the prescribed covariances requires at least 819.](tree-messages/Radius.md)

[Reproduce the checks](tree-messages/README.md#reproduction) · [Download the evidence](Tree-messages.zip)

## Different graphs, identical optima, and a stronger bisection argument

[Finding 89](graph-cuts/Attachments.md) distinguishes the printed and formal graphs on every exact listing of the stated generator. Every optimum survives. [A six-edge change](graph-cuts/Clouds.md) separates cheap cubic bisections from exact lifts.

A [sharp gadget bound](graph-cuts/Corners.md) and a [different test mixture](graph-cuts/Tests.md) give written extensions. The minimum-bisection excess over one rises from $2^{-89}$ to $2^{-78}$, and the sparsest-cut excess from $2^{-93}$ to $2^{-80}$. These figures compare variants of this proof.

[Reproduce the checks](graph-cuts/README.md#reproduction) · [Download the evidence](Graph-cuts.zip)

## A fixed program with one read per bit, and two checks on clique counting

[Finding 40](resource-counts/Reads.md) now has a Lean proof for all lengths. If a prearranged stream has a free cursor and only input reads count, one program handles every truth table. The actual theorem charges for this resource. The [basis result](resource-counts/Bases.md) also identifies exactly which power-basis choices preserve polynomial time.

[Finding 87](resource-counts/Grid.md) corrects two descriptions of the clique algorithm. A [separate argument](resource-counts/Uniform.md) recovers one fixed program at the limiting baseline exponent and shows why the formal test alone cannot ensure it.

[Reproduce the checks](resource-counts/README.md#reproduction) · [Download the evidence](Resource-counts.zip)

## How much can one oracle gate cost?

[Note 156](note-156/README.md) uses a different budget in the Lean version of Proposition 11.1. For one oracle, the least budget at 128 input bits is 16,384 under the formal convention and 268,451,840 under the printed convention. The [comparison proof](note-156/Comparison.lean#L839-L915) separates the circuit classes for every real exponent above one and shows why the proposition still transfers.

## When do three bases suffice modulo three?

[Finding 85](note-213/Climb.md) concerns the zero product in the overview. The [stronger deletion argument](note-213/Products.md) allows any q − 1 losses from 2(q − 1) generating sets and explains why that is the limit.

[Three bases suffice through dimension five](note-213/Three.md) over the three-element field. [The independent computation](note-213/FixedBasis.md) proves a stronger prescribed-basis conclusion through dimension four. The question in general dimension remains open in this audit.

[Reproduce the checks](note-213/README.md#reproduction) · [Download the evidence](Note-213.zip)

## The smaller threshold holds, and a matrix filter can reject an identity

The [Lean proof for finding 37](levels-and-shifts/Levels.md) recovers the paper’s stated bound. For [finding 38](levels-and-shifts/Primes.md), an unsatisfiable seven-variable instance passes with one legal prime limit and fails with the next. The theorem's algebraic hypothesis excludes this language.

[Finding 84](levels-and-shifts/Decision.md) gives a signed matrix representing the identity that fails the filter for every delay. The report proves why the decision theorem survives a change of representative.

[Reproduce the checks](levels-and-shifts/README.md#reproduction) · [Download the evidence](Levels-and-shifts.zip)

## Does note 165 need the omitted input checks?

[Seven Lean modules](note-165/README.md) show exactly how much the minimum verifier width can change. Both versions of Theorem 1.3 hold with full access restored. [A compiler now repairs every qualifying verifier](audit-dec27/repair165/README.md), including when the time budget is too small to copy the input. The automaton lower bound holds even if the solver only has to handle valid inputs with no repeated transition keys. These are follow-ups to findings 16 and 19.

## Five branching edges and one variable matrix entry

For [triangulated spaces](decision-problems/Branching.md), contractibility is decidable with at most four edges that belong to three or more triangles. With exactly five it is undecidable, even on acyclic inputs. The [group argument](decision-problems/Presentations.md) explains how much of the construction can stay fixed.

For [matrix mortality](decision-problems/OneEntry.md), varying one positive odd integer in a single matrix suffices. These extensions leave both original lower bounds intact.

[Reproduce the checks](decision-problems/README.md#reproduction) · [Download the evidence](Decision-problems.zip)

## Why skipping the scan is insufficient

[Finding 54 revisited](note-192/Names.md) traces one variable number to a final constraint in Lean. For x⁶⁴, writing that number in binary would take about 678 petabytes. Assigning dense numbers before computing the original names avoids this cost. The theorem requires computability.

The [two-run argument](note-192/TwoRuns.md) also proves that the undecidable family can use a fixed equation template with just two changing literal blocks. Both contain the same number of copies of the same letter. One changing block cannot suffice in this model.

[Reproduce the checks](note-192/README.md#reproduction) · [Download the evidence](Note-192.zip)

## Which changes to a clause affect proof length?

[Finding 8](note-171/Order.md) changes a sparsity test. Reordering the literals preserves every individual refutation. [Finding 83](note-171/Repetitions.md) changes which lines may be copied from an input clause. A checked five-line proof separates two conventions, and the distinction persists at growing clause widths. Both eventual lower bounds survive.

[Reproduce the checks](note-171/README.md#reproduction) · [Download the evidence](Note-171.zip)

## How much do the majority and matching proofs establish?

The [majority argument](formula-matching/Majority.md) gives a stronger lower bound of n^2.53579 / 5,800,000 for monotone formulas. The local allocation reaches its limit between 2.53579272 and 2.53579273. A 105-bit example shows what goes wrong at 2.5358. [Finding 82](formula-matching/Active.md) explains exactly what the negative graph can reveal in the matching construction.

For the matching rank bound, [affine rows](formula-matching/Affine.md) tolerate any fixed error below one. With [unrestricted errors](formula-matching/Errors.md), the minimum rank is eventually exponential exactly when the tolerance is eventually exponentially small.

[Reproduce the checks](formula-matching/README.md#reproduction) · [Download the evidence](Formula-matching.zip)

## Which choices are fixed in the lower bounds?

[Finding 80](model-quantifiers/Starts.md) determines the exact cost of a single starting state, including silent moves. The [size calculation](model-quantifiers/Sizes.md) for choiceless computation distinguishes three ways of counting inputs, and the [orbit proof](model-quantifiers/Orbit.md) sharpens a key bound from p^(n/2) to p^(n+1) for n positive. Both bounds concern the number of elements in an orbit.

The [Frege check](model-quantifiers/Frege.md) verifies how one extra rule gives a one-line proof if the system can depend on the input. The theorem fixes a single system. All three main results survive these checks.

[Reproduce the checks](model-quantifiers/README.md#reproduction) · [Download the evidence](Model-quantifiers.zip)

## How far are the hard cubes from linear programming?

[Finding 79](note-168/README.md) extends the paper’s small experiments to the full parameters of note 168. At dimension 4,194,304, the probability of satisfying a necessary condition for a generic linear objective is below 2⁻⁵¹². The [eight-vertex replay](note-168/FullInstance.md) gives a concrete example. The proof of the probability bound uses independent random phases.

The abstract query lower bound survives. It holds even after conditioning on the geometric failures. Proving hardness for cubes that satisfy the condition remains a separate question.

[Reproduce the checks](note-168/README.md#reproduction) · [Download the evidence](Note-168.zip)

## How often is the sorting problem hard?

[Finding 77](circuit-inputs/Headers.md) gives two valid inputs that differ in two header bits and have opposite outputs at the same block length. On uniform raw input an all-zero circuit fails less than once in 2^524288 trials, since almost every header is invalid. At each large length a particular valid header makes even approximate sorting hard, including when keys cannot tie.

The [circuit review](circuit-inputs/README.md) also checks the tensor ordering in the proof, the communication hierarchy separation and the exact depth needed in the parity bound.

[Reproduce the checks](circuit-inputs/README.md#reproduction) · [Download the evidence](Circuit-inputs.zip)

## What can a proof assume about the path to an optimum?

In [finding 74](proof-scope/Geometry.md) a standard simplex pivot rule returns to the starting basis after six moves. The unique optimum is just one edge away. The diameter proof uses an improving path, which does exist.

[Seven mathematical checks](proof-scope/README.md) also cover the two cube arguments, graph weighting and flows, and two topology results. The reports separate the wording issues from stronger conclusions obtained under the actual hypotheses.

[Reproduce the checks](proof-scope/README.md#reproduction) · [Download the evidence](Proof-scope.zip)

## Can the input layout supply the answer?

[Finding 73](note-160/README.md) gives a fixed processor that decides any property of input length if the choice between one and two bits per cell is unrestricted. Theorem 10.3 includes a condition that rules this out. The [length check for finding 47](note-160/README.md#follow-up-on-finding-47) also shows that the actual reduction meets the omitted minimum.

## What do two spare systems guarantee?

[Finding 72](note-220/README.md) checks the hidden coin in note 220. With a one-bit string and two spares the coins disagree one time in three. Even after discarding the coin labels, one measurement gives a result that perfect agreement rules out. The motivating example becomes accurate as the string grows.

[The 28-system inequality](note-220/Entropy.md) survives this check. A separate [calculation of the error terms](note-220/Losses.md) lowers the sufficient coefficient from 100,000 to 555.5. This is a written argument with selected machine checks.

[Reproduce the checks](note-220/README.md#reproduction) · [Download the evidence](Note-220.zip)

## How long does a three-literal input take?

[Finding 71](note-174/README.md) proves that a machine with a time budget based only on literal count can miss the end of its first clause. In note 174, the verified reduction uses the full unary input length. A [93-bit binary example](note-174/ProofSearch174.md) shows why that choice matters.

## Where do the hypotheses change the answer?

In [finding 66](findings-66-68/Gates.md), one query reaches exactly one-third error at four entries with arbitrary starting states. The paper’s numbered gates require two queries. The lower bound applies to a solver for every promised table.

[Finding 67](findings-66-68/Minima.md) gives an infinite equality test whose five reported sizes all rise when variables are fixed. [Finding 68](findings-66-68/Residues.md) gives infinitely many counterexamples to a conditional reading of a joint probability bound. Two calculations agree on the [four symmetric optimizers](findings-66-68/Winners.md) at one million bits. These distinctions leave the formal main theorems intact.

[Reproduce the checks](findings-66-68/README.md#reproduction) · [Download the evidence](Findings-66-68.zip)

## What do the intermediate checks miss?

For [finding 64](findings-62-65/Walk.md), two walks agree on every one-step shuffle count. After two steps one has a collision score close to 1 and the other exceeds 2^780,260,371. [Finding 63](findings-62-65/Levels.md) puts a nearly sharp bound on this score when both walks meet the theorem’s mixing requirement.

For [finding 62](findings-62-65/Shift.md), three exact rank calculations tighten the upper bound on one limit from 289 to 195.140625. In [finding 65](findings-62-65/Ports.md), deleting loops changes almost every answer in one selected family, while the corresponding CNF keeps the exact number of violated clauses.

[Reproduce the checks](findings-62-65/README.md#reproduction) · [Download the evidence](Findings-62-65.zip)

## Goldreich follow-up · What needed fixing?

[The new Lean proofs](goldreich-repairs/README.md#finding-69--which-values-does-the-proof-need) give exact conditions under which both applications fit the tighter bound. The [paper patch](goldreich-repairs/paper/scope.patch) explains the difference where it arises. The [verdict tool](goldreich-repairs/checker/verdict.py) now distinguishes a passing group from a passing project. Proving and registering the unused statement fixed the separate test case from finding 70.

The [three new arithmetic proofs passed the authors’ checker](goldreich-repairs/results/ranges.log). An [early attempt](goldreich-repairs/results/note18.log) stopped while locating Mathlib. The [full Linux replay](final-review/note18.log) subsequently passed.

[Reproduce the repairs](goldreich-repairs/README.md#reproduction) · [Download the patch, proofs and logs](Goldreich-repairs.zip)

## Do findings 59–61 change the main theorems?

**The OR and rank bounds survive.** In [finding 59](findings-59-61/Support.md), the guarantee for a good round falls by 37.5% in a ten-variable example. In [finding 60](findings-59-61/Lifetimes.md), the cap can change at most 2/31 of the rounds. A [shorter proof](findings-59-61/Prefix.md) keeps the OR bound using the stricter degree test and at most the first half of the scales, rounded up, in the many-scale case.

In [finding 61](findings-59-61/Conditioning.md), two sampling procedures agree on every recorded distribution even at a fixed evaluation point. In one of them a later polynomial determines the first d−2 choices. The authors’ actual sampling rule excludes that example.

[Reproduce the checks](findings-59-61/README.md#reproduction) · [Download the reports and evidence](Findings-59-61.zip)

## How far did the Goldreich verification get?

The [initial check](goldreich-verification/README.md) matched the 22 theorem headers to distinct statements and checked the final logical step in isolation. The [completed Linux run](final-review/README.md#3-replay-all-of-goldreichs-note-18) subsequently verified all 22 named theorems, all 134 registered supporting steps and project-wide coverage. All three deliberately invalid cases were rejected.

[Finding 70](goldreich-verification/README.md#finding-70--what-does-a-pass-line-establish) shows why the final exit status matters. In a separate arithmetic test, four proofs passed and all three controls worked. The full checker still rejected the project because an extra statement went unused.

[Reproduce the checks](goldreich-verification/README.md#reproduction) · [Download the evidence](Goldreich-verification.zip)

## Do findings 56 and 58 change the main theorems?

**Both results survive.** For [finding 56](findings-56-58/Rank.md), counting a smaller set of solutions recovers both conclusions of the paper's wider lemma. In the four-element example, 64 of 16,384 solutions already suffice.

For [finding 58](findings-56-58/Transport58.md), the tests disagree on the actual first round for both colors. The [numerical replay](findings-56-58/numerical.log) checked the saved states and all four final rounded outputs. The [graph calculation](findings-56-58/Endpoints.md) shows that the two same-color estimates alone suffice for the 0.1202 N bound.

[Reproduce the checks](findings-56-58/README.md#reproduction) · [Download the evidence](Findings-56-58.zip)

## What does the Goldreich proof establish?

[Note 18](proof-followups/goldreich/README.md) proves that public-key encryption exists **if** a specific version of Goldreich’s function is hard to reverse. The printed Lean statement matches the source. [Finding 69](proof-followups/goldreich/Endpoint.md) explains why two parameter values omitted from an intermediate theorem do not change the headline result.

[Finding 56](proof-followups/finding-56/README.md) also leaves the main result intact. Every application has at least 64 times the required field size. For [finding 58](proof-followups/finding-58/README.md), replacing the tables preserves the main bisection bound even though the two tests disagree on some inputs.

[Reproduce these checks](proof-followups/README.md#reproduction) · [Download the reports and evidence](Proof-followups.zip)

## Does finding 57 change the main results?

**Both lower bounds in note 177 survive.** The [December 23 follow-up](finding-57/README.md) traces the weighting difference through the proof. At a [valid first leaf](finding-57/First-leaf.md), the two tests disagree on almost every row the leaf covers. Together those rows occupy less than 2⁻³⁴⁴ of the full space in the worked example. The allowance is 1/8. The report also explains why the general proof works under either definition.

[Reproduce the checks](finding-57/README.md#reproduction) · [Download the evidence](Finding-57.zip)

## What changes when you compare two walks?

In [note 196](model-examples/Walk.md), applying the overview’s shuffle inequality directly to a walk on four labels gives **4/3 ≤ 8/9**, which is false. The paper and Lean proof compare two independent draws. The same example then gives **740/729 ≤ 104/81**, which holds. A [standalone Lean check](model-examples/196/FourPoints.lean) verifies both calculations.

In [note 176](model-examples/Loops.md), changing one lookup on a loop changes the output of the explicit function used in Theorem 1.2. The authors disclose the variant, and the lower bound still follows. [Three shorter examples](model-examples/Domains.md) cover list lengths, minimum program sizes and binary digits.

[Reproduce all 14 checks](model-examples/README.md#reproduction) · [Download the reports and checks](Model-examples.zip)

## Which cases do the proofs cover?

[Eight comparisons](statement-comparisons/README.md) examine six disclosed modeling choices and two descriptions of formal results. In [note 211](statement-comparisons/Grid.md), the paper allows a four-element field example excluded by the corresponding Lean lemma. The numerical bounds hold across all 16,384 solutions. In [note 177](statement-comparisons/Weighted-rows.md), a weighted set passes the formal test even though no nonempty subset passes the paper's equal-weight test with the same positions fixed.

[Note 216](statement-comparisons/Round-conditions.md) gives examples in both directions. Each of two one-round tests accepts a table sequence the other rejects. [Reproduce all eight comparisons](statement-comparisons/README.md#reproduction) or [download the evidence](Statement-comparisons.zip).

## Pair sampling, word equations and graph covers

In [note 192](additional-checks/Padding.md), the padding recipe for x⁶⁴ specifies a scan of more than 36 quintillion candidate names. A [Lean proof](additional-checks/Padding.lean) shows that sorting only the relevant names and removing duplicates produces exactly the same ordered list. The theorem promises computability without a running-time bound.

[Note 185](additional-checks/Pair-sampling.md) illustrates why the size of each equation matters when sampling pairs. [Note 195](additional-checks/Graph-covers.md) gives a connected cover beyond the formal statement's scope. Both numerical arguments survive the checks. [Reproduce the examples](additional-checks/README.md) or [download the evidence](Additional-checks.zip).

## Three more checks on the mathematical statements

[Note 160](scope-checks/README.md#note-160) asks for at least as many output bits as input bits. A five-state machine satisfies the formal conclusion of Lemma 9.2 while printing just `100` or `10100` for arbitrarily long inputs. The main lower bound uses only an upper bound on length.

[Note 185](scope-checks/README.md#note-185) allows 255 replacement terms to read the original bit 255 times. In [note 195](scope-checks/README.md#note-195), changing a value on a pair with no edge can change a boundedness test without changing the graph’s weighted edges.

[Lean and Python checks](scope-checks/README.md#reproduction) · [Download the examples](Scope-checks.zip)

## Note 14 · Standards review and test reporting

The [evidence table recount](note-014/metrics/README.md) finds that **14 of 71** second texts meet the stated one-fifth threshold. Rounding brings the published count to 15. A clean Lean build also located 150 theorem declarations in the reported definition lines.

Nine of 88 documents report more items in both readings than the first reading listed. The totals balance, but the records lack a matching rule that would let a reader reconstruct the lower end of the estimated 80–170 remaining omissions. [Read the analysis](note-014/readings/README.md) · [Check all 88 rows](note-014/readings/reading_counts.py) · [View results](note-014/readings/reading_counts.log)

In a separate [test of the reporting tools](note-014/verdicts/README.md), turning on detailed logging changed the final counts for the same two simulated outcomes. A second example shows that a proof failure can hide a timeout. Neither example establishes how often this occurred in the published runs. [Reproduce the standards checks](note-014/README.md)

## Note 15 · Processor test reporting

Two Arm hardware summaries counted **192 processor faults as shared faults** even though the Lean parser rejected the instruction and the model never executed it. A separate emulator run adds 96 cases. Of 1,907 x86 control inputs, 110 stayed unchanged and 76 changed inputs were rejected by the model.

The [report](note-015/Processor-review.md) also traces a stored pass verdict with a disclosed failed comparison, identifies two supported encodings absent from the hardware sweep and distinguishes repeated mutation trials from distinct source edits. The evidence concerns test reporting and coverage. The skipped comparisons do not refute the instruction theorem.

[Lean check](note-015/ParseCheck.lean) · [Reproduce the results](note-015/README.md) · [Check outputs](note-015/logs/) · [Download the evidence](Note-015-evidence.zip)

## Note 172 · Theorem 10.3 and the missing guarantee

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/lifting.tex#L40-L46) says a transformation preserves whether a puzzle has a solution. The [authors explain](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/README.md#L50) that the formal theorem checks only one direction.

The [review](note-172/Note-172-review.md) shows how **one extra switch can turn an impossible puzzle into a solvable one** while meeting the formal conditions. A solvable puzzle has no sound proof of impossibility, so the promised lower bound on proof length holds automatically. The example concerns an alternative circuit allowed by the statement. It does not show that the authors’ circuit behaves this way or refute their main result.

[Lean checks](note-172/LiftingCheck.lean) · [Size bounds](note-172/SizeBounds.lean) · [Four-row example](note-172/slots_test.py) · [Reproduction guide](note-172/README.md) · [Download the evidence](Note-172-evidence.zip)

## Main theorem findings

| Paper | What the formal statement guarantees | Checks |
|---|---|---|
| [165 · Word RAMs, Theorem 1.3](main-theorems/Main-theorem-review.md#1-a-verifier-can-lose-its-time-bound-and-its-test-name) | **Confirmed omission.** The statement allows a verifier that reads a time bound of 16 as 0 and cannot address the test name. The proof constructs a verifier with enough space. | [Library machine](main-theorems/main_ram/library/LibraryCheck.lean) · [In-memory machine](main-theorems/main_ram/VerifierCheck.lean) · [Width bounds](main-theorems/main_ram/WidthBounds.lean) |
| [187 · 3SUM, Theorems 5.3 and 7.2](main-theorems/Main-theorem-review.md#2-the-reduction-statement-permits-a-solvers-only-successful-size-to-be-skipped) | **Disclosed difference.** A particular answer can skip a solver’s only successful size. The full theorems also yield common cutoffs for [circuits](audit-dec27/circuit187/README.md) and [short RAM programs](audit-dec27/programs187/README.md). The paper describes one procedure that works with every qualifying oracle. | [Quantifiers](main-theorems/main_reduction/ReductionCheck.lean) · [Finite checks](main-theorems/main_reduction/check_lengths.py) |

Neither example refutes Theorem 1.1 of its paper. The [report](main-theorems/Main-theorem-review.md) traces both findings through the proofs and explains the limits of the four targeted Lean checks. [Browse the evidence](main-theorems/) or [download the full set of checks](Main-theorem-checks.zip).

## Original specification findings

| Area | What the review found | Evidence |
|---|---|---|
| TLS 1.3 | **Potential specification gap.** The Lean sender checks accept all 256 level bytes for `user_canceled`. [RFC 9846 §6.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-6.1) gives no explicit two-value requirement for this alert. | [RFC interpretation](Specification-review.md#1-tls-13-alert-levels-for-user_canceled) · [Lean checks](SpecChecks.lean#L10-L34) |
| JSON Web Signature and Encryption | The general readers preserve results for some input changes that the representation premises exclude. | [Lean reader checks](SpecChecks.lean#L36-L61) |
| Locally correctable codes | An empty code satisfies both correction predicates. The paper requires a nonempty code. | [Note 205](Specification-review.md#3-an-empty-set-qualifies-as-a-locally-correctable-code) |
| Delsarte's linear program | Changing a coordinate outside the finite input can change feasibility in the model. | [Note 201](Specification-review.md#4-a-finite-linear-program-depends-on-values-outside-its-input) |
| Standards index | Matching by the last component of a name counts at least two definitions as theorems. | [Count reproduction](Specification-review.md#5-the-standards-index-counts-some-definitions-as-theorems) |

These findings concern specifications, theorem coverage, and reporting. They do not establish a vulnerability in a deployed implementation or disprove a headline mathematical result.

## Scope

The source scan covered 222 notes and traced 3,060 named theorem entries across 204 paper projects. Direct comparisons with the papers and standards were selective. The Lean 4.34.1 build covered 242 modules from the standards project. This review does not certify every specification or independently replay every proof.

- [Per-note coverage](results/coverage.tsv) and [theorem-to-statement map](results/map-all.tsv)
- [Standards declaration records](results/standards-locks.tsv) and [applied project records](claim-review.csv)
- [Compilation and audit logs](logs/) and [Lean axiom checks](rebuild/CheckDeps.lean)

The [original evidence archive](Review-evidence.zip) includes the [six standards regression proofs](SpecChecks.lean) and its own checksums. The [repository checksums](SHA256SUMS.txt) cover the reviews, their source files and their downloadable archives.
