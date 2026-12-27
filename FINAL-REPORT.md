# Final specification review of Crypto Notes

**27 December 2026** · [Upstream revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) · [Decisions on all 93 findings](final-review/REGISTER.md) · [Reproduction](final-review/README.md)

**Goldreich’s full Note 18 proof passed the [Linux replay](final-review/note18.log#L214).** Lean verified that the encryption result follows if the stated assumption holds. Whether that assumption is true remains a separate question. Neither of the two flagged issues overturns the theorem. [See the evidence](#goldreichs-theorem).

**None of the 93 observations disproves a main theorem.** Several do change what readers can safely infer from a formal statement. In Note 160, for example, the original construction misses every input in a restricted class discussed in the paper. A separate proof in this audit recovers the restricted result.

This report gives a decision on each of the [92 findings on the opening list](https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/FINDINGS.md). It also includes [finding 93](v1-audit/173/README.md), added during the review, for a total of **93 observations** at [audit revision 21a2b15](https://github.com/Deicyde/crypto-notes-audit/tree/21a2b15926b604fd43802a69edcc12f34bbc5fc9). The [separate v1.0 main-theorem review](v1-audit/README.md) has its own review window and publication schedule.

## What requires attention

| Primary recommendation | Findings | How to read it |
|---|---:|---|
| Qualify the claim | 23 | State an assumption, a restriction or the extra argument needed for a broader reading. Some were already disclosed by the authors. |
| Correct a local detail | 19 | Clarify wording, a definition or a step in an explanation. The reviewed evidence preserves the main conclusion. |
| Keep the scope explicit | 32 | A boundary case or alternative model behaves differently. The stated result accommodates the difference. |
| Improve reporting | 18 | Distinguish proof coverage, trial counts and test outcomes. Five entries use deliberately constructed test cases. |
| Leave the interpretation open | 1 | The review did not establish how strictly to read the alert-level requirement in TLS. |
| **Total** | **93** | Each observation has one primary recommendation. |

The classifications are editorial judgments. The [register](final-review/REGISTER.md) gives the consequence and evidence for each row. Several rows concern the same theorem, and some show that an apparent problem disappears when the exact assumptions are applied. Dividing 93 by the number of theorems would give a misleading error rate.

## Where the distinction matters

### 1. A proof construction misses every input in a restricted class

[Finding 92, Note 160](note-160-strict/README.md) concerns a problem in which variables are chosen in turn. In the restricted version, the two kinds of choices must alternate. The original formal proof ends its construction with consecutive choices of the same kind. **None of its outputs belongs to that restricted class.**

Imagine a solver required to give the right answer only on alternating inputs. It could give the wrong answer on everything the original construction sends it and still keep its promise. The audit [checked this separation in Lean](note-160-strict/Scope.lean). The example says nothing about whether such a solver is fast.

The upstream numbered theorem addresses the general problem. The paper also makes a stronger remark about the restricted problem. The audit [supplies a different construction and proof](note-160-strict/StrictBound.lean) with strict alternation and at most three literals per clause. Readers citing the restricted result should include the additional argument. The [follow-up on the main theorem](v1-audit/160/README.md) explains which resource bounds it uses.

### 2. A verifier can lose access to its input

In [finding 16, Note 165](main-theorems/Main-theorem-review.md#1-a-verifier-can-lose-its-time-bound-and-its-test-name), a verifier with three-bit words can read a time limit of 16 as zero. Its largest address is 7, while the test name is at address 12. The formal requirements can still accept this verifier because they check its answer and time bound without explicitly requiring it to read every argument intact.

The authors’ construction provides enough space. The audit [proved both stronger versions in Lean](note-165/fits/README.md). A caller who needs that extra guarantee can use the strengthened statements. The [main separation](v1-audit/165/Width.md) uses the original guarantee about which inputs are accepted within the deadline.

### 3. A reported comparison sometimes ran only one side

[Finding 26, Note 15](note-015/Processor-review.md#1-the-shared-fault-counter-only-reads-the-processors-outcome) concerns 192 hardware trials and 96 emulator trials labeled as shared faults. The comparison code skipped the model for all 288. Those records establish a fault on the processor or emulator side. They cannot establish agreement with the model. The instruction theorem assumes a successful model step, so these skipped cases do not contradict it.

The report should separate measured agreement, skipped cases and accepted exceptions. The [stored comparison with nine differences](note-015/Processor-review.md#3-a-stored-pass-includes-a-failed-comparison) illustrates why a single pass label can obscure what was tested.

### 4. Four variable occurrences can take a million bits to read

[Finding 71, Note 174](note-174-automation/README.md) asks how to count the size of a formula. One audited pair has just four occurrences of variables. With the paper’s encoding, a long variable name puts the first distinguishing bit at position 1,000,030. A machine that must produce the right proof for both inputs has to reach that position. Counting just the four occurrences misses the cost of reading the input.

The formal running time counts encoded bits. A separate [equivalence proof](note-174-automation/Equivalence.lean) explains when shorter, normalized names permit a different measure. The [main lower bound](v1-audit/174/README.md) counts lines in a proof and survives this distinction.

### 5. Extra variables turn into extra clauses

[Finding 93, Note 173](v1-audit/173/README.md) concerns a construction that repeatedly expands a logical formula. In the [small example](v1-audit/173/indices.log), the first expansion declares 88 unused variables. The next expansion generates 259,424 extra clause identifiers. This goes beyond merely repeating a clause.

The [written analysis](v1-audit/173/Growth.md) shows that the ratio of the two counts can grow without bound. The proof still works because there are substitutions that transfer proofs between the two formulas. The rerun checked the finite examples and arithmetic. The general transfer argument is a written proof.

## Goldreich’s theorem

[Note 18, Theorem 10.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Statements.lean#L8-L12) gives a conditional result. **If** the specified version of Goldreich’s function is hard to reverse in the stated sense, **then** public-key encryption with the stated security guarantee exists. A second, stronger premise yields additional conclusions. The formal encryption game covers one-bit messages. The [authors identify the extension to longer messages](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/lean/README.md#L9-L13) as outside this formalization. Checking the implication leaves its premise as an assumption.

**Full replay passed on 27 December 2026.** The [Linux job](https://github.com/Deicyde/crypto-notes-audit/actions/runs/52140149132/job/161226969913) ran from a clean build directory with [Lean 4.34.1 and the pinned Mathlib revision](final-review/versions.log). It built all 1,408 local modules and separately recompiled the 37 modules needed for the statements. The checker [reported 22,820 declarations replayed for the main theorem](final-review/note18.log#L42).

All four groups passed. We [matched the output](final-review/replay-summary.log) against 22 named theorem and statement pairs and 134 registered supporting steps. Each group reported only the three standard axioms. The checker rejected a wrong proof, a theorem restated as true and an ill-typed definition. The [final project verdict](final-review/note18.log#L214) confirmed coverage and exit code zero.

We reran the authors’ unmodified checker with Lean’s own kernel. This provides an independent run of their verification procedure. It shares their definitions, proof checker and foundational assumptions. The [earlier missing-dependency log](goldreich-repairs/results/note18.log) records an incomplete attempt that the Linux run supersedes.

| Question | Evidence and conclusion |
|---|---|
| Did two omitted values matter? | [Finding 69](goldreich-repairs/README.md) concerns Theorem 29.11(a). The paper permits β ≤ 2ᵐ. Lean requires β + 2 ≤ 2ᵐ. At m = 4 the limits are 16 and 14. The [three audit proofs](goldreich-repairs/results/ranges.log) show that both applications fit the tighter range for sufficiently large inputs. They leave the two endpoints themselves unproved. |
| Does the headline proof rely on the disputed intermediate statement? | The [source trace](goldreich-verification/trace/imports.log) reaches 977 local files from the main proof module and no module in the separate `Paper.General` branch. The full project includes both branches. |
| Did the checker accept an invalid Goldreich proof? | [Finding 70](goldreich-verification/README.md#finding-70--what-does-a-pass-line-establish) used a separate arithmetic test. Four named proofs passed, then the checker correctly rejected the project because a statement went unused. A selected group can pass while project-wide coverage remains unchecked. |
| Which checks were reproduced separately? | The source filters covered 1,408 local modules. All [22 named theorem headers](goldreich-verification/trace/Registry.md) matched distinct statements. Lean also checked the [final logical step](goldreich-verification/compose/Specialize.lean) with earlier results supplied as hypotheses. These checks have a narrower scope than a full replay. |

## What the review covered

The final [Linux rerun of the additional Note 160 and 174 proofs](https://github.com/Deicyde/crypto-notes-audit/actions/runs/52142193844/job/161233515541) passed. Both [transcripts](final-review/README.md#2-repeat-the-selected-checks) matched the expected outputs across 27 audit modules and 183 axiom reports. These proofs supplement the upstream work.

The [source check](final-review/coverage.log) confirmed the file counts for all 222 numbered notes, totaling 139,373 tracked Lean files. It reconciled 245 groups in 204 paper projects against the pinned Git objects. All 3,060 named theorem entries and 7,808 supporting entries appeared at the recorded source locations, including six sites that generate declarations. The [standards build list](rebuild/built.txt) contains 242 distinct modules.

The audit used automated inventory checks across the repository and selected direct comparisons with papers and standards. We examined whether particular examples meet the written assumptions, whether the disputed step is used, and whether the main conclusion needs it. A source match identifies a declaration. A successful Lean run checks the formal proposition. Reading the intended claim and comparing it with that proposition is a separate task.

The review did not independently compare every proposition with its paper, rebuild every project, or assess deployed systems. [Finding 1](Specification-review.md#1-tls-13-alert-levels-for-user_canceled) remains an interpretation question. The model accepts every byte for one cancellation alert level. The review did not establish a standards violation.

**Publication recommendation.** Put scope restrictions beside the affected claims, identify which stronger statements have separate proofs, and publish whole-project verdicts alongside test counts. Reopen a finding when new evidence changes its consequence or the relevant source changes.
