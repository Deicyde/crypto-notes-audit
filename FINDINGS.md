# Findings index

**69 distinct observations** from the review of [upstream revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). Each row links to its evidence. The numbers are reference IDs. They do not rank severity.

The count includes disclosed choices, differences in wording, out-of-domain examples and test reporting. A single cause gets one row even when several records or papers illustrate it. The deeper checks for notes 159, 172 and 178 and the clause-table theorem recount update existing entries. Rows 32, 33, 45 and 46 demonstrate reporting behavior on synthetic data. The [degree check in note 217](theorem-examples/README.md#note-217--a-distinction-about-degree) confirms a distinction the specification already makes and is excluded.

**No main theorem has been disproved.** A witness can satisfy the written conditions even when the upstream construction avoids that behavior. Read each linked report for the exact scope of its tests.

| ID | Note or area | Type | Observation and evidence |
|---:|---|---|---|
| 1 | [TLS 1.3](Specification-review.md#1-tls-13-alert-levels-for-user_canceled) | Open interpretation | All 256 level bytes pass the sender check for `user_canceled`. The standard’s intended restriction remains uncertain. |
| 2 | [JWS and JWE](Specification-review.md#2-two-json-theorems-exclude-equivalent-representations) | Scope | Two reader guarantees require exact object lists even when the readers accept equivalent representations. |
| 3 | [205](Specification-review.md#3-an-empty-set-qualifies-as-a-locally-correctable-code) | Definition | An empty code satisfies both correction predicates. |
| 4 | [201](Specification-review.md#4-a-finite-linear-program-depends-on-values-outside-its-input) | Definition | Changing an entry outside the finite linear program can change feasibility. |
| 5 | [Standards](Specification-review.md#5-the-standards-index-counts-some-definitions-as-theorems) | Reporting | The index counts definitions as theorems and misses [72 theorem references](follow-up/Further-review.md#3-the-standards-index-drops-72-theorem-references-across-15-documents). |
| 6 | [142](Specification-review.md#other-places-where-the-exact-wording-matters) | Boundary | At dimension zero a point passes the sphere homology check and a two-point sphere fails. |
| 7 | [154](Specification-review.md#other-places-where-the-exact-wording-matters) | Wording | The summary drops the evenness condition retained by the theorem. |
| 8 | [171](Specification-review.md#other-places-where-the-exact-wording-matters) | Convention | Degree and overlap count distinct ordered clauses. Reordering one copy can change both tests. |
| 9 | [184](Specification-review.md#other-places-where-the-exact-wording-matters) | Wording | Interpolation can query the target location. The [verifier example](theorem-examples/README.md#note-184--eight-zero-weight-slots-use-a-different-address) also repeats addresses. |
| 10 | [203](Specification-review.md#other-places-where-the-exact-wording-matters) | Boundary | Regularity alone does not ensure that the designated vertices capture every incidence. |
| 11 | [211](Specification-review.md#other-places-where-the-exact-wording-matters) | Boundary | The rank functions can both return zero for a nonzero unary identity. The theorem guards arity. |
| 12 | [172](note-172/Note-172-review.md) | Disclosed | The lifting statement preserves satisfiability in one direction. A switch can make an impossible input solvable. |
| 13 | [178](theorem-examples/README.md#note-178--a-general-solver-can-print-an-unnecessarily-long-answer) | Disclosed | The restricted solver is given d. A general solver can take superpolynomial time on trivial groups just to print an answer. |
| 14 | [159](theorem-examples/README.md#note-159--different-samplers-can-have-disjoint-outputs) | Disclosed | An alternative sampler can satisfy the formula guarantee with completely disjoint outputs on a positive grid. |
| 15 | [216](Specification-review.md#disclosed-differences-between-the-papers-and-lean) | Disclosed | The certified truncation estimate is 10⁻¹². The paper gives 2⁻¹⁶⁰. |
| 16 | [165](main-theorems/Main-theorem-review.md#1-a-verifier-can-lose-its-time-bound-and-its-test-name) | Omission | Theorem 1.3 can accept a verifier too narrow to access the time bound and test name correctly. |
| 17 | [187](main-theorems/Main-theorem-review.md#2-the-reduction-statement-permits-a-solvers-only-successful-size-to-be-skipped) | Disclosed | The reduction guarantee can start after a solver’s only successful input size. |
| 18 | [162](follow-up/Further-review.md#1-note-162-allows-a-program-to-lose-part-of-its-input) | Representation | Two distinct packed bit strings are indistinguishable to every program at the permitted width. |
| 19 | [165](follow-up/Further-review.md#2-note-165-silently-ignores-a-nonexistent-accepting-state) | Definition | A nonexistent accepting state can be silently ignored in an automaton encoding. |
| 20 | [MLS](follow-up/Further-review.md#the-generic-list-encoder-can-lose-elements) | Boundary | The generic list writer collapses the empty list and a list with one zero-byte element. |
| 21 | [TLS 1.3](follow-up/Further-review.md#a-reserved-version-value-changes-the-tls-label) | Disclosed | A reserved placeholder changes the version label while leaving the offer predicate true. |
| 22 | [204](follow-up/Further-review.md#5-note-204-can-assign-influence-3-to-a-constant-function) | Boundary | A constant function can receive influence 3 outside the required distance condition. |
| 23 | [199](follow-up/Further-review.md#6-three-further-domain-checks) | Boundary | Counting measure on two points can make the raw probability helper return −1. |
| 24 | [208](follow-up/Further-review.md#6-three-further-domain-checks) | Boundary | At degree zero no largest finite radius exists. |
| 25 | [215](follow-up/Further-review.md#6-three-further-domain-checks) | Boundary | An empty flow satisfies the integer predicate below the minimum parameter of the circular definition. |
| 26 | [15](note-015/Processor-review.md#1-the-shared-fault-counter-only-reads-the-processors-outcome) | Reporting | 192 hardware trials labeled as shared faults skipped model execution. An emulator adds 96. |
| 27 | [15](note-015/Processor-review.md#2-only-1721-of-1907-x86-controls-were-changed-and-modeled) | Control coverage | Only 1,721 of 1,907 x86 control cases were both changed and modeled. |
| 28 | [15](note-015/Processor-review.md#3-a-stored-pass-includes-a-failed-comparison) | Disclosed | A stored PASS includes a comparison with nine differences and a documented driver problem. |
| 29 | [15](note-015/Processor-review.md#4-the-hardware-byte-sweep-misses-two-supported-x86-encodings) | Test coverage | Two supported long x86 no-op encodings fall outside the stated hardware sweep. |
| 30 | [15](note-015/Processor-review.md#5-counts-of-trials-and-distinct-edits-answer-different-questions) | Counting convention | Repeated mutation and instruction trials mean the published totals exceed counts of distinct cases. |
| 31 | [15](note-015/Processor-review.md#6-additional-counter-behavior) | Reporting | The decoder rows leave 100 x86 and five Arm inputs outside both headline categories. |
| 32 | [15](note-015/Processor-review.md#6-additional-counter-behavior) | Synthetic example | A next address equal to the starting address gets the out-of-range label. |
| 33 | [15](note-015/Processor-review.md#6-additional-counter-behavior) | Synthetic example | Mixed availability can report zero run and one compared for a single encoding. |
| 34 | [173](theorem-examples/README.md#note-173--repeating-a-clause-changes-size) | Representation | The named-family check allows arbitrarily many copies of one clause or the collapse of duplicates. |
| 35 | [143](theorem-examples/README.md#note-143--an-even-cover-need-not-be-a-partition) | Disclosed | An evenly weighted cover can meet a target no disjoint partition achieves, across every split of four bits. |
| 36 | [184](theorem-examples/README.md#note-184--eight-zero-weight-slots-use-a-different-address) | Construction | Eight inactive slots in the additivity test repeat a different address. Their weights are zero. |
| 37 | [141](theorem-examples/README.md#note-141-has-two-different-thresholds-for-theorem-52) | Disclosed | At d = 3 and r = ℓ = 2 the checked threshold in Theorem 5.2 is 1,416,852 levels higher. |
| 38 | [141](theorem-examples/README.md#note-141-permits-an-out-of-range-prime-limit) | Boundary | Using the singleton domain size as the prime limit can accept an impossible instance. The theorem requires at least two. |
| 39 | [154](theorem-examples/README.md#note-154-permits-perturbations-outside-the-papers-rank-domain) | Boundary | The perturbation condition permits a negative entry, making every lower bound automatic off the paper’s domain. |
| 40 | [164](theorem-examples/README.md#note-164--one-input-bit-can-cost-a-quadratic-number-of-steps) | Disclosed | The RAM theorem counts steps. One input read can cost 3n² + 6 steps, and a direct substitution of units would fail. |
| 41 | [216](theorem-examples/README.md#note-216--equal-individual-probabilities-can-hide-different-joint-behavior) | Disclosed | Two overlapping eligible pairs can have different joint selection probabilities under the two constructions. |
| 42 | [14](note-014/readings/README.md#clause-counts) | Reporting | Nine of 88 reported overlaps exceed the first list’s size. Reconstructing the lower estimate of 80 remaining omissions requires the matching rule. |
| 43 | [14](note-014/readings/README.md#sentence-counts) | Reporting | Three documents have zero missing sentences and one correction group each. The tables do not link groups to sentences. |
| 44 | [14](note-014/readings/README.md#the-random-sample-used-earlier-tables) | Reproducibility | After the disclosed corrections, 19 of 400 sampled entries no longer match a document, clause and kind in the published tables. |
| 45 | [14](note-014/verdicts/README.md#logging-changes-the-final-count) | Synthetic example | Turning on detailed logging moves a simulated compilation failure into the explained count because two edits share one reporting key. |
| 46 | [14](note-014/verdicts/README.md#a-proof-failure-can-replace-a-timeout) | Synthetic example | The runner classifies a simulated proof failure as `theorem` after ten timeouts, without reaching a later failing input. |
| 47 | [160](scope-checks/README.md#note-160) | Omission | Lemma 9.2 omits the minimum output length. A five-state machine can satisfy the formal conclusion with only three or five output bits for arbitrarily long inputs. |
| 48 | [185](scope-checks/README.md#note-185) | Construction | The 255 replacement terms can all read the original bit. Repeated names also let a 510-position equation reduce to two effective bits. |
| 49 | [195](scope-checks/README.md#note-195) | Representation | The bound on weights includes pairs with no edge, even though rank and local comparisons ignore them. See the [three-vertex check](additional-checks/Graph-covers.md#a-label-on-a-missing-edge-changes-boundedness). |
| 50 | [14](note-014/metrics/README.md#a-percentage-rounds-up) | Counting error | Rounding 124 of 634 matching lines to 20% raises the number of qualifying second texts from 14 to 15. |
| 51 | [14](note-014/metrics/README.md#the-definition-files-contain-proofs) | Reporting | The 42,204 definition lines include 150 theorem declarations spanning 601 lines in 50 files. |
| 52 | [14](note-014/metrics/README.md#two-totals-have-different-scopes) | Reporting | The 1,462 comparison records shown alongside 34 rank A documents include 29 for two documents in ranks B and C. |
| 53 | [185](additional-checks/Pair-sampling.md) | Wording | Picking an equation before picking a pair can give uniform samples while the cut cost varies. Proposition 7.2 uses the correct aggregate. |
| 54 | [192](additional-checks/Padding.md) | Efficiency | The padding recipe for x⁶⁴ enumerates at least 2⁶⁵−1 candidates under literal evaluation. Lean verifies a sparse alternative gives the same ordered list. |
| 55 | [195](additional-checks/Graph-covers.md) | Scope | A connected 4,096-sheet cover fits the phrase “every further cover” but fails the formal requirement of regularity over the original grid. |
| 56 | [211](statement-comparisons/Grid.md) | Disclosed scope | Lemma 5.2 allows B = Q = 4. The Lean theorem requires 2B ≤ Q. The excluded example meets both numerical bounds. [Every main-proof use has at least 64 times the required field size.](proof-followups/finding-56/README.md) [A smaller grid recovers both conclusions over the full printed range.](findings-56-58/Rank.md) |
| 57 | [177](statement-comparisons/Weighted-rows.md) | Disclosed definition | A weighted set passes while every equal-weight subset fails for the same partial row. [Impact analysis](finding-57/README.md) shows different deletion decisions at a valid first leaf. Both main bounds survive. |
| 58 | [216](statement-comparisons/Round-conditions.md) | Disclosed scope | Each version of the one-round test in Lemma 7.6 accepts a synthetic sequence of tables the other rejects. [A replacement sequence preserves the main bound.](proof-followups/finding-58/README.md) [Both real first rounds exhibit the mismatch.](findings-56-58/Transport58.md) [The two same-color estimates alone suffice.](findings-56-58/Endpoints.md) |
| 59 | [209](statement-comparisons/Admissibility.md) | Disclosed definition | For the same polynomial, testing the degree of a support instead of each derivative changes the growth factor from 1 to 2. |
| 60 | [209](statement-comparisons/Lifetimes.md) | Disclosed construction | Capping lifetimes preserves all 20 observed sets of variables in the example, yet flips the final round's classification. |
| 61 | [211](statement-comparisons/Conditioning.md) | Disclosed scope | Two procedures induce the same recorded distribution. Their conditional entropies given the evaluation point are 2 and 258/257. |
| 62 | [195](statement-comparisons/Shift.md) | Documentation | The shift identity holds for a polynomial agreeing with the finite product modulo xᴾ. Applied to the product itself, it fails even at the constant term. |
| 63 | [196](statement-comparisons/Levels.md) | Documentation | A quotient in a comment needs k ≤ t. For four rotations of a square, the checked product bound is valid with zero factor and b₂ = 2. |
| 64 | [196](model-examples/Walk.md) | Wording | The shuffle inequality fails for a four-point walk read directly from the overview. It holds for the paper’s comparison of independent draws. |
| 65 | [176](model-examples/Loops.md) | Disclosed construction | Changing one loop lookup flips the answer in the explicit family. Both inputs give identical contradictory equations when loop entries are removed. |
| 66 | [148](model-examples/Domains.md#note-148) | Scope | The overview says any length. The formal lists have length 2ᵏ. Two extensions of the same length-seven lists give opposite promised answers. |
| 67 | [155](model-examples/Domains.md#note-155) | Documentation | Five minimum-size definitions can return zero for an impossible task on infinite inputs. The attainment theorem assumes a finite input index. |
| 68 | [207](model-examples/Domains.md#note-207) | Wording | One binary polynomial cannot encode all four remainders modulo four. The paper’s per-digit statement works on all eight three-bit inputs. |
| 69 | [18 · Goldreich](proof-followups/goldreich/README.md) | Disclosed scope | Theorem 29.11(a) allows β ≤ 2ᵐ. Lean requires β + 2 ≤ 2ᵐ. [Both applications fit the tighter range.](proof-followups/goldreich/Endpoint.md) |
