# Crypto Notes audit v1.0

**28 December 2026** · [Findings by impact](v1-audit/IMPACT.md) · [Investigation log](v1-audit/README.md) · [Reproduction record](v1-audit/impact.log)

## Do the formal proofs establish the papers’ main claims?

**We found no counterexample to a main conclusion under its stated assumptions.** We did find a printed cost formula that fails on a two-step program, an endpoint where no solver can meet the premise, and a restricted case that needs a separate proof. Those are three different reasons to qualify what the formal proofs establish.

We followed potential failures into the proofs of the main results for **74 of 204 registered projects**. The combined register contains **111 observations**, including earlier work.

This independent, AI-assisted audit concerns [one revision of Anthropic’s crypto-notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). The [decision table](v1-audit/IMPACT.md) gives the impact and evidence for each observation. The [investigation log](v1-audit/README.md) includes rejected objections as well as confirmed discrepancies. The [earlier specification review](FINAL-REPORT.md) explains the broader comparison.

## Four results worth fixing or clarifying

### A verifier can lose its deadline and the name of its test

In [finding 16, Note 165](audit-dec27/Summary.md), the formal conditions permit a verifier with three-bit words on a four-word input. A deadline of 16 reads back as zero. Only addresses 0 through 7 are available, but the library puts the test name at address 12. Changing that name cannot affect the run. The example satisfies the acceptance condition because both the source program and the verifier always reject.

This matters if a reader assumes every qualifying verifier can access all its arguments. Theorem 1.3 asks whether a suitable verifier exists. [A separate Lean proof](audit-dec27/repair165/README.md) supplies one with enough room, so the existence claim survives.

### A literal simulation bound fails when space is zero

In [finding 103, Note 163](v1-audit/163/Review.md), a two-step program reads the first input bit and returns it. On a leading zero it can finish with all registers zero, so its charged space is zero. Multiplying the allowed running time by a positive power of that space gives the simulator **zero steps**. To meet that budget it must halt before it reads the bit. It would then answer the same way on a leading one.

The literal per-input estimate fails under the formal space measure. [Charging at least one unit](audit-dec27/unit163/README.md) removes this obstruction. For nonnegative time exponents, the repair covers every positive space exponent strictly below the appendix’s cutoff. The SAT lower bound stands. The paper should state the minimum charge explicitly.

### A theorem can hold without saying anything at one endpoint

In [finding 99, Note 187](v1-audit/187/Review.md), the three introductory results assume a solver meeting a cost limit and a fixed success or advantage requirement. At the parameter value one, the budget is exactly the list length. The input wires alone exceed it in the circuit model. In the formal machine model each input instruction reads one bit, and the required performance needs more reads than the budget allows.

This rules out the premise at that endpoint. The implication holds there because nothing satisfies its assumptions. The conclusions for strict exponent savings survive. The argument for the machine model depends on reading one bit at a time.

### A restricted claim needs a separate proof

In [finding 92, Note 160](v1-audit/160/Review.md), the numbered theorem covers quantified Boolean formulas. A remark additionally restricts them to strictly alternating quantifiers and clauses of width at most three. Consider “there exist x and y such that x or y.” This formula is true, but its two consecutive existential quantifiers violate strict alternation. A solver that rejects inputs outside the restricted class need not give the right answer on this formula. That defeats a premise of the unrestricted argument.

The authors disclose that the restricted remark is outside their formal proof. The [audit proof](note-160-strict/README.md) recovers the restricted result. The numbered theorem stands.

## What happened to the discrepancies in findings 55–60?

| Finding | Evidence | Effect on the main result |
| --- | --- | --- |
| [55 · Graph covers](grid-covers/Covers.md) | A connected cover with 4,096 sheets falls outside the formal regularity condition. | A separate argument covers the wider graph statement. |
| [56 · Finite fields](proof-followups/finding-56/README.md) | Lean requires a larger field for a supporting lemma. | At each use in the main proof the field is at least 64 times as large as the formal requirement. |
| [57 · Weighted rows](v1-audit/177/Rows.md) | The paper deletes rows that Lean retains on an actual line of a proof. | [Both lower bounds survive.](finding-57/README.md) The row-by-row decisions need not coincide. |
| [58 · Table updates](v1-audit/216/Rounds.md) | The two tests disagree on the same data. | Filling only the entry at −5 recovers the four bounds needed for Theorem 1.1. This repair does not establish the stronger printed decimals. |
| [59 and 60 · Degree of OR](v1-audit/209/rounds/Rounds.md) | Testing the union of supports changes the permitted guesses. Truncating random lifetimes can change the loss in either direction. | A second Lean proof uses both paper conventions simultaneously and obtains the same main theorem and corollary. |

The last case illustrates why the size of a discrepancy can be misleading. For one round, the two products can differ by an [arbitrarily large factor](v1-audit/209/rounds/Product.md). The proof only needs a bound on the average logarithm of that product. The second calculation checks this average directly.

## What the counts mean

The [index](FINDINGS.md) contains **111 observations**. Several can concern the same proof, and some record choices the authors disclosed. The [classification by consequence](v1-audit/IMPACT.md) gives 26 qualifications, 26 local issues, 40 differences of scope, 18 reporting observations and one unresolved interpretation. A qualification can already have a repair. The [open question](Specification-review.md#1-tls-13-alert-levels-for-user_canceled) concerns two readings of a cancellation alert rule in the earlier review. None of these counts estimates an error rate.

The focused log covers **74 of 204** registered paper projects. The other 130 have no dedicated row in this log. The project inventories for those 74 list 1,086 theorem entries and 2,712 supporting steps. These figures describe the source material. They do not measure how many proofs we independently repeated. The [accounting transcript](v1-audit/impact.log) records the reconciliation.

## Evidence and limitations

We compared definitions, followed dependencies to the conclusions and checked proposed counterexamples against the actual hypotheses. Where a step failed, we looked for another proof or a restriction that the application already satisfied. The individual records distinguish written arguments, finite computations and Lean proofs. A successful Lean check establishes the formal proposition under its assumptions. Matching that proposition to a paper also requires interpreting the definitions. A successful finite test alone establishes no general theorem.

In the [last check, Note 191](v1-audit/191/carries/Result.md), the issue was whether a wrong guess could make a machine that runs forever appear to halt. We proved a stronger test in Lean and used it to derive Theorem 1.3 again. A false positive required changing the signs in the construction. The paper and formal proof use the correct signs.

The review was selective. It did not rebuild every project or certify every theorem. Earlier observations on standards and test reporting are carried forward. The main-theorem review did not assess cryptographic hardness, implementation security or attacks. See the [reproduction instructions](v1-audit/IMPACT.md), the commands in the individual investigations and the [file checksums](SHA256SUMS.txt).

## Review period

The focused review began on 27 December 2026 at 16:31 UTC with [92 observations already on record](https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/FINDINGS.md). We closed new investigations at 15:42 UTC on 28 December at the requester’s direction, about 23 hours into the planned 48-hour window. Work ran in separate sessions with gaps. Final checks and publication followed. The early close shortened the planned rechecks, so this report describes the evidence collected through that cutoff.
