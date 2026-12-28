# How the 111 observations affect the claims

**No recorded counterexample overturns a main conclusion.** The closest cases require a second argument to justify a stronger statement, or show that an assumption can never hold at a particular parameter. The difference matters when someone cites the result.

This is a review checkpoint for [the first 111 observations][index] and [74 notes with targeted follow-ups][log]. It extends the [earlier assessment of 93 observations](../final-review/REGISTER.md). Each ID below links to its initial evidence. The [living index](../FINDINGS.md) also links to later work. These are judgments about the impact of the evidence, independent of whether the authors disclosed a choice.

## Which conclusions need attention?

| Priority for readers | Count | Meaning |
| --- | ---: | --- |
| Main conclusion refuted | 0 | A counterexample meets the actual hypotheses and contradicts the conclusion. |
| Qualification | 26 | A stronger claim needs another argument, a model restriction or a narrower range. Includes repaired cases. |
| Local | 26 | A detail of the definition, description or calculation needs care. The actual proof avoids the issue. |
| Scope | 40 | A genuine difference is permitted by the claim or excluded by its assumptions. |
| Reporting | 18 | The evidence concerns counting or test interpretation. Five cases use synthetic examples. |
| Open | 1 | The intended reading remains unsettled. |

A refutation would warrant changing a main conclusion. For a qualification, check what the formal statement alone establishes and which additional argument the evidence supplies. The remaining categories have no demonstrated effect on a main result. A single theorem can have several observations. These counts cannot be used to calculate an error rate.

The earlier register recommended what to edit. This table asks what a reader may conclude. Four earlier entries therefore move categories. In 14 the alternate sampler satisfies the existence claim. In 73 both numbered results already require the omitted time condition. In 82 the proof permits exceptions to the informal description. In 91 the sharper degree requires a separate lemma, even though the main separation holds at either degree. These four changes reflect the question being asked.

## Four decisions checked again

* **[92 · Note 160](160/Review.md)** concerns strict alternation in a remark. The original agreement hypothesis fails on a concrete true formula. The audit has a separate proof of the restricted lower bound.
* **[99 · Note 187](187/Review.md)** concerns the endpoint with a linear budget. An impossible premise makes a conditional assertion vacuous at that endpoint. It says nothing adverse about the conclusions for smaller positive savings.
* **[103 · Note 163](163/Review.md)** concerns a literal zero in a per-input bound. A minimum charge removes the obstruction. For nonnegative time exponents the transfer still covers the appendix’s full open interval of positive space exponents.
* **[111 · Note 184](184/Review.md)** concerns reusing the same proof table. The separation is large, but each verifier is entitled to a different witness.

## What was checked

The [accounting script](check_impact.py) matches IDs and initial evidence targets to the frozen index and reconciles the 74 note numbers with the paper project manifests and [source map](../results/map-all.tsv). Those projects list 1,086 theorem entries and 2,712 supporting steps. These are inventory counts. A note appears here if the log contains a focused review. This does not mean that every declaration or even every theorem in that note was independently checked.

The remaining 130 of 204 registered paper projects have no dedicated row in this snapshot of the main-theorem log. The [earlier review](../FINAL-REPORT.md) covers additional material. Entries on standards, prior cryptographic work and test reporting are carried forward from that review. The five synthetic reporting checks are 32, 33, 45, 46 and 70. This pass adds no assessment of cryptographic hardness or implementation security. Our confidence is highest in the specific finite witnesses and the exact implications checked by Lean. Identifying those implications with the paper’s claims also requires reading the definitions and following the proof. Each of the four reviews above records where that comparison was made by hand.

Run **python3 -B v1-audit/check_impact.py /path/to/crypto-notes** in a full audit checkout with the pinned source revision available. Compare [the transcript](impact.log).

## Decisions by ID

| ID | Note or topic | Impact | What a reader can infer |
| ---: | --- | --- | --- |
| [1](../Specification-review.md#1-tls-13-alert-levels-for-user_canceled) | TLS 1.3 | Open | The cancellation alert rule still admits competing readings. |
| [2](../Specification-review.md#2-two-json-theorems-exclude-equivalent-representations) | JWS and JWE | Qualification | Reordered fields can be accepted outside the round-trip guarantee. |
| [3](../Specification-review.md#3-an-empty-set-qualifies-as-a-locally-correctable-code) | 205 | Local | An empty code passes the test. The paper uses nonempty codes. |
| [4](../Specification-review.md#4-a-finite-linear-program-depends-on-values-outside-its-input) | 201 | Local | The finite optimization needs a boundary convention. Zero extension preserves the optimum. |
| [5](../Specification-review.md#5-the-standards-index-counts-some-definitions-as-theorems) | Standards | Reporting | The theorem inventory mixes declaration types and omits references. |
| [6](../Specification-review.md#other-places-where-the-exact-wording-matters) | 142 | Scope | The dimension-zero example is outside the four-dimensional recognition argument. |
| [7](../Specification-review.md#other-places-where-the-exact-wording-matters) | 154 | Local | The overview needs the parity restriction already present in the theorem. |
| [8](../Specification-review.md#other-places-where-the-exact-wording-matters) | 171 | Scope | Clause order changes a local test. A consistent order retains the bound. |
| [9](../Specification-review.md#other-places-where-the-exact-wording-matters) | 184 | Local | The interpolator can query the target itself. |
| [10](../Specification-review.md#other-places-where-the-exact-wording-matters) | 203 | Scope | The incidence example fails an additional hypothesis of the theorem. |
| [11](../Specification-review.md#other-places-where-the-exact-wording-matters) | 211 | Scope | The unary example is outside the allowed arity. |
| [12](../note-172/Note-172-review.md) | 172 | Qualification | A lifting lemma gives only one implication. The main application has a separate projection. |
| [13](../theorem-examples/README.md#note-178--a-general-solver-can-print-an-unnecessarily-long-answer) | 178 | Qualification | The fast solver receives an extra parameter. A separate algorithm recovers the joint guarantee. |
| [14](../theorem-examples/README.md#note-159--different-samplers-can-have-disjoint-outputs) | 159 | Scope | Two samplers can have disjoint outputs and both fulfill the existence claim. |
| [15](../Specification-review.md#disclosed-differences-between-the-papers-and-lean) | 216 | Qualification | The certified precision is weaker. Both actual applications also meet the sharper estimate. |
| [16](../main-theorems/Main-theorem-review.md#1-a-verifier-can-lose-its-time-bound-and-its-test-name) | 165 | Qualification | Verifier arguments can exceed the available width. Separate Lean proofs recover the fitting versions. |
| [17](../main-theorems/Main-theorem-review.md#2-the-reduction-statement-permits-a-solvers-only-successful-size-to-be-skipped) | 187 | Qualification | A uniform cutoff and efficient access require distinct arguments. The result depends on the model. |
| [18](../follow-up/Further-review.md#1-note-162-allows-a-program-to-lose-part-of-its-input) | 162 | Scope | Packed layouts differ at fixed width. The simulation permits width changes. |
| [19](../follow-up/Further-review.md#2-note-165-silently-ignores-a-nonexistent-accepting-state) | 165 | Local | Rejecting invalid accepting states preserves both bounds. |
| [20](../follow-up/Further-review.md#the-generic-list-encoder-can-lose-elements) | MLS | Scope | Zero-length list elements fall outside the round-trip premise. |
| [21](../follow-up/Further-review.md#a-reserved-version-value-changes-the-tls-label) | TLS 1.3 | Scope | The highest-version label and the offer test answer different questions. |
| [22](../follow-up/Further-review.md#5-note-204-can-assign-influence-3-to-a-constant-function) | 204 | Scope | The constant-function example violates the distance assumption. |
| [23](../follow-up/Further-review.md#6-three-further-domain-checks) | 199 | Scope | The counterexample has mass two. The theorem requires mass one. |
| [24](../follow-up/Further-review.md#6-three-further-domain-checks) | 208 | Scope | The degree-zero endpoint is outside the theorem. |
| [25](../follow-up/Further-review.md#6-three-further-domain-checks) | 215 | Scope | The applications exclude the problematic flow bounds. |
| [26](../note-015/Processor-review.md#1-the-shared-fault-counter-only-reads-the-processors-outcome) | 15 | Reporting | Recorded comparisons include trials that skipped the model. |
| [27](../note-015/Processor-review.md#2-only-1721-of-1907-x86-controls-were-changed-and-modeled) | 15 | Reporting | The number of changed and modeled controls is smaller than the trial count. |
| [28](../note-015/Processor-review.md#3-a-stored-pass-includes-a-failed-comparison) | 15 | Reporting | A recorded pass includes an accepted exception. |
| [29](../note-015/Processor-review.md#4-the-hardware-byte-sweep-misses-two-supported-x86-encodings) | 15 | Reporting | Two cases absent from the hardware sweep appear in decoder tests. |
| [30](../note-015/Processor-review.md#5-counts-of-trials-and-distinct-edits-answer-different-questions) | 15 | Reporting | Repeated inputs limit what can be inferred from trial counts. |
| [31](../note-015/Processor-review.md#6-additional-counter-behavior) | 15 | Reporting | The comparison counts reconcile, but the headline categories omit some inputs. |
| [32](../note-015/Processor-review.md#6-additional-counter-behavior) | 15 | Reporting | A synthetic test mislabels a return to the starting address. |
| [33](../note-015/Processor-review.md#6-additional-counter-behavior) | 15 | Reporting | A synthetic test records incompatible run and comparison counts. |
| [34](../theorem-examples/README.md#note-173--repeating-a-clause-changes-size) | 173 | Scope | Repeated clauses change size. The separate transfer retains the proof separation. |
| [35](../theorem-examples/README.md#note-143--an-even-cover-need-not-be-a-partition) | 143 | Scope | Overlap can defeat a generic conversion. The actual construction gives a partition. |
| [36](../theorem-examples/README.md#note-184--eight-zero-weight-slots-use-a-different-address) | 184 | Scope | Zero-weight slots leave all answers unchanged. |
| [37](../theorem-examples/README.md#note-141-has-two-different-thresholds-for-theorem-52) | 141 | Qualification | The formal threshold is higher. A separate Lean induction recovers the paper’s bound. |
| [38](../theorem-examples/README.md#note-141-permits-an-out-of-range-prime-limit) | 141 | Local | Require a prime limit of at least two as the theorem does. |
| [39](../theorem-examples/README.md#note-154-permits-perturbations-outside-the-papers-rank-domain) | 154 | Scope | The factorization used in the proof excludes negative entries. |
| [40](../theorem-examples/README.md#note-164--one-input-bit-can-cost-a-quadratic-number-of-steps) | 164 | Qualification | Replacing machine steps by input reads can invalidate the cost claim. |
| [41](../theorem-examples/README.md#note-216--equal-individual-probabilities-can-hide-different-joint-behavior) | 216 | Scope | The required individual rates do not determine joint sampling. |
| [42](../note-014/readings/README.md#clause-counts) | 14 | Reporting | The omission estimate needs the matching rule behind the overlap counts. |
| [43](../note-014/readings/README.md#sentence-counts) | 14 | Reporting | The published tables do not reconcile corrections with missing-sentence totals. |
| [44](../note-014/readings/README.md#the-random-sample-used-earlier-tables) | 14 | Reporting | Reproducing the historical draw requires the earlier tables and seed. |
| [45](../note-014/verdicts/README.md#logging-changes-the-final-count) | 14 | Reporting | A synthetic identifier collision changes a logged count. |
| [46](../note-014/verdicts/README.md#a-proof-failure-can-replace-a-timeout) | 14 | Reporting | A synthetic example hides timeouts and leaves a case untested. |
| [47](../scope-checks/README.md#note-160) | 160 | Qualification | The formal lemma omits a length floor. The construction meets it. |
| [48](../scope-checks/README.md#note-185) | 185 | Scope | Repeated names reduce effective size. The actual collision bound suffices. |
| [49](../scope-checks/README.md#note-195) | 195 | Local | The construction meets the stronger weight condition on absent edges. |
| [50](../note-014/metrics/README.md#a-percentage-rounds-up) | 14 | Reporting | Rounding before selection changes which texts qualify. |
| [51](../note-014/metrics/README.md#the-definition-files-contain-proofs) | 14 | Reporting | The reported line count includes entire files. |
| [52](../note-014/metrics/README.md#two-totals-have-different-scopes) | 14 | Reporting | The totals combine documents from different ranks. |
| [53](../additional-checks/Pair-sampling.md) | 185 | Local | The proposition uses the required pair weighting. |
| [54](../additional-checks/Padding.md) | 192 | Scope | The literal names can be very long. Shorter names preserve the construction. |
| [55](../additional-checks/Graph-covers.md) | 195 | Qualification | The formal cover condition is narrower. A separate proof covers all finite further covers. |
| [56](../statement-comparisons/Grid.md) | 211 | Qualification | The printed grid lemma has a wider range. Both main applications meet the stronger premise. |
| [57](../statement-comparisons/Weighted-rows.md) | 177 | Scope | The weighting changes actual deletion decisions. Both lower bounds survive. |
| [58](../statement-comparisons/Round-conditions.md) | 216 | Qualification | The one-round tests disagree on actual data. Replacement tables preserve the bound. |
| [59](../statement-comparisons/Admissibility.md) | 209 | Scope | Different one-round guarantees still yield the stated bound for OR. |
| [60](../statement-comparisons/Lifetimes.md) | 209 | Scope | The cap changes which rounds count. The direct count suffices. |
| [61](../statement-comparisons/Conditioning.md) | 211 | Qualification | The recorded distribution loses conditional information. The rank proof needs only the recorded data. |
| [62](../statement-comparisons/Shift.md) | 195 | Local | The explanation should distinguish the two shift polynomials. |
| [63](../statement-comparisons/Levels.md) | 196 | Local | The displayed quotient needs the restriction used in the proof. |
| [64](../model-examples/Walk.md) | 196 | Local | The estimate uses two independent draws. |
| [65](../model-examples/Loops.md) | 176 | Scope | The actual transformation preserves each assignment’s false-clause count. |
| [66](../model-examples/Domains.md#note-148) | 148 | Qualification | The formal promise uses powers of two. Other lengths require a specified extension. |
| [67](../model-examples/Domains.md#note-155) | 155 | Local | The zero minimum on infinite inputs does not affect the finite theorem. |
| [68](../model-examples/Domains.md#note-207) | 207 | Local | The probability estimate counts all inputs together. |
| [69](../proof-followups/goldreich/README.md) | 18 · Goldreich | Qualification | The intermediate endpoint restriction is stronger. The earlier review checked both applications. |
| [70](../goldreich-verification/README.md#finding-70--what-does-a-pass-line-establish) | 17–18 · Checker | Reporting | A synthetic test shows why an overall checker verdict matters. |
| [71](../note-174/README.md) | 174 | Qualification | With unrestricted variable names a literal count need not cover reading the input. The main proof counts lines. |
| [72](../note-220/README.md) | 220 | Local | The finite example is excluded by the proof’s conditions. |
| [73](../note-160/README.md) | 160 | Local | Both numbered statements include the time condition omitted from the introduction. |
| [74](../proof-scope/Geometry.md) | 219 | Scope | Existence of a path does not require a particular pivot rule to succeed. |
| [75](../proof-scope/Influence.md) | 217 | Local | The degree formula is an upper bound. |
| [76](../proof-scope/FullRows.md#5-checks-and-the-one-small-wording-discrepancy) | 218 | Local | The redundancy statement starts at two variables. |
| [77](../circuit-inputs/Headers.md) | 145 | Scope | The bound fixes the word-length factor. |
| [78](../circuit-inputs/TensorOrder.md) | 145 | Local | Product coordinates must be restored to the original order. |
| [79](../note-168/README.md) | 168 | Scope | The sampled orientations need not come from geometric linear programs. |
| [80](../model-quantifiers/Starts.md) | 166 | Scope | A single starting state changes the exact count without defeating the lower bound. |
| [81](../model-quantifiers/Sizes.md) | 167 | Qualification | The numerical exponent depends on whether the size counts equations or encoded bits. |
| [82](../formula-matching/Active.md) | 153 | Local | The formal approximation permits rare exceptions to the description. |
| [83](../note-171/Repetitions.md) | 171 | Scope | Repetitions change finite probabilities. The stricter large-input bounds also hold. |
| [84](../levels-and-shifts/Decision.md) | 181 | Scope | A single passing representation suffices. |
| [85](../note-213/Climb.md) | 213 | Local | The theorem already requires a nonzero product. |
| [86](../note-156/README.md) | 156 | Scope | Charging for oracle inputs changes the classes. The stronger result still implies the target. |
| [87](../resource-counts/Grid.md) | 183 | Local | A retained fraction is bounded only in the range used in the proof. |
| [88](../resource-counts/Uniform.md) | 183 | Qualification | The formal quantifiers permit different programs. A separate construction gives one baseline program. |
| [89](../graph-cuts/Attachments.md) | 185 | Scope | The graphs differ but the cuts used for the claimed bounds agree. |
| [90](../graph-cuts/Clouds.md) | 185 | Scope | The optimum doubles. The other cuts need only the weaker proved estimate. |
| [91](../pigeonhole/Locality.md) | 170 | Qualification | A separate Lean lemma recovers degree one where the original proof uses degree two. |
| [92](../note-160-strict/README.md) | 160 | Qualification | Strict alternation needs a separate proof for the remark. The numbered theorem is unrestricted. |
| [93](173/README.md) | 173 | Qualification | Different clause counts require a substitution argument to transfer proof bounds. |
| [94](183/Greedy.md) | 183 | Scope | Different batch assignments retain all required pairs. |
| [95](184/README.md) | 184 | Qualification | Exact sampling with bounded fair bits fails. Adjusting the lists preserves the needed rejection bound. |
| [96](203/README.md) | 203 | Local | The logarithmic edge-count description needs a field restriction. |
| [97](168/README.md) | 168 | Scope | One extra test changes finite query complexity. Both distributional bounds hold. |
| [98](162/README.md) | 162 | Scope | Different invalid states affect a valid simulation. The final answers agree. |
| [99](187/README.md) | 187 | Qualification | At exponent one the three introductory solver premises are empty in the stated bit models. |
| [100](190/README.md) | 190 | Scope | The two network constructions handle backward orbits differently. Each supports the subgroup test. |
| [101](152/README.md) | 152 | Qualification | The formal threshold alone misses equality. The actual graph covers the endpoint. |
| [102](152/Layout.md) | 152 | Scope | Two very different acceptance sets both meet the existence claim. |
| [103](163/README.md) | 163 | Qualification | Literal zero cost defeats the per-input simulation examples. Positive minimum charges restore the transfer. |
| [104](175/README.md) | 175 | Scope | Conflicting shared values enlarge a corollary’s domain. The main application supplies consistent values. |
| [105](150/README.md) | 150 | Scope | Both cubic polynomials meet the existence claim despite widespread disagreement. |
| [106](158/README.md) | 158 | Local | The literal traversal can overflow at finite sizes. The paper uses another code and the corollary is asymptotic. |
| [107](195/Bridges.md) | 195 | Local | The degree comment needs to say which variable is expanded first. |
| [108](201/Sampled.md) | 201 | Qualification | A sampled histogram cannot replace the binomial starting profile in the stronger pointwise estimate. |
| [109](205/Radius.md) | 205 | Local | The abstract defect guarantee is an upper bound. The actual tree attains equality. |
| [110](207/Arch.md) | 207 | Local | The plotted exponential rate does not bound each finite ratio. |
| [111](184/Shared.md) | 184 | Scope | The two verifiers can require incompatible proofs. Theorem 8.2 lets each choose its own. |

[index]: https://github.com/Deicyde/crypto-notes-audit/blob/160f3a5580a7c510f0633ae5579a1aa8e4a003af/FINDINGS.md
[log]: https://github.com/Deicyde/crypto-notes-audit/blob/160f3a5580a7c510f0633ae5579a1aa8e4a003af/v1-audit/README.md
