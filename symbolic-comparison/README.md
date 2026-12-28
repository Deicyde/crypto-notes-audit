# Comparing the Crypto Notes audit with Symbolic Software’s review

[Symbolic Software’s article, 23 December 2026][blog] · [Our v1.0 report](../REPORT-v1.0.md) · [Recount with source rows](evidence.md) · [Reproduction script](recount.py)

**The reviews ask different questions.** Symbolic asks what a practitioner could reasonably conclude from a title or a claim of formal verification. We ask whether the statements checked in Lean cover the paper’s claims, and whether a discrepancy changes a main result. A proof can pass that second test while offering little practical guidance.

For example, we successfully replayed Note 18’s existence proof in Lean. The authors also explain why the construction is impractical. For Note 90, we found two places where Symbolic’s wording can give readers the wrong impression about how often the two graders agreed.

## What the two reviews cover

| | Symbolic Software | This audit |
| --- | --- | --- |
| Scope | Reports surveying 222 notes and selects ten cases covering 13 notes. | [Inventoried 222 notes](../FINAL-REPORT.md#what-the-review-covered). The [focused review](../v1-audit/impact.log) has entries for 74 of 204 registered paper projects. |
| Evidence | Interprets claims against the authors’ papers, documentation, data and reported hardware tests. | Compares definitions and proofs, constructs examples, reruns selected checks and supplies additional Lean proofs where possible. |
| Main conclusion | The way results are presented can encourage stronger practical inferences than the evidence supports. | [None of the 111 observations](../v1-audit/IMPACT.md) refuted a main conclusion under its stated assumptions. Several broader readings needed qualifications or separate proofs. |

The article’s ten cases are editorial selections. Our 111 observations include reporting discrepancies, disclosed choices and multiple entries about the same result. Comparing the totals as error rates would be misleading.

Three of the article’s sections concern notes with numbered observations in our [earlier review](../final-review/REGISTER.md). These are Notes 14, 15 and 18. The article also covers Notes 3, 5, 6, 7, 25, 28, 40, 41, 88 and 90. None of the 13 has a dedicated row in the [74-project follow-up](../v1-audit/README.md). The Note 90 recount below is new to this comparison. It leaves the v1.0 register unchanged.

## Note 90 · What the graders actually reported

[Section 6 of the article][section6] questions whether the graders’ prior knowledge influenced their judgments. That concern survives the recount. The records distinguish supplying a name from claiming to remember an outcome. They also record uncertainty on individual questions.

### 1. How many graders reported recall?

The article starts a sentence with “Both AI judges” and later says they “recalled the fate of 70 of the 82 broken proposals.” The sentence can be read collectively. A reader could also take it to mean that both reported recall on each of those 70 proposals.

We joined the two [source tables][data] by ID, selected the 82 ePrint records labeled `broken` by the study, and counted the two [self-reported recall fields][instructions] separately.

| Graders reporting recall | Proposals |
| --- | ---: |
| Both | 60 |
| First only | 5 |
| Second only | 5 |
| Neither | 12 |
| **Total** | **82** |

**A precise reading is that at least one grader reported recall for 70 proposals, and both did so for 60.** The [ten records with different answers](evidence.md#reported-recall) account for the difference. For example, [2009/542][one] records yes/no, while [2009/566][two] records no/yes. The [formal statement][counts] explicitly switches from requiring both graders for naming to accepting either for recall. The responses cannot establish what a model actually remembered.

### 2. Did both graders explicitly say yes in all 18 cases?

Symbolic reports that on 18 entries classified as generic, “the AI judges explicitly checked yes” on a question about a concealed feature or an extra hint. The total of 18 follows the [study’s rule][rule]. That rule accepts a yes paired with an unclear answer. A yes paired with a no does not qualify.

Of the 60 generic competition entries, **13 had two yes answers to the same question**. Another **five had one yes and one unclear answer**. In all five the graders both answered no on the first question and answered yes/unclear on the second. [Each of the five rows is linked here](evidence.md#direct-questions).

**All 18 meet the study’s criterion. Only 13 show explicit agreement.** The [paper][paper90] and its [formal statement][counts] disclose the five uncertain responses. The discrepancy is in how the article describes agreement. The published total is reproducible.

### What the Lean checks establish

Symbolic is right that checking a calculation cannot establish that the input labels are accurate or free of hindsight bias. Its description of the formal work as two percentage calculations understates the scope. The [Lean project][scope90] also [checks the reclassification][reclass] of those 18 entries. [Moving them](evidence.md#reclassifying-the-18-entries) changes the reported rates from 57% versus 7% to 45% versus 10%. A separate [sensitivity theorem][sensitivity] and [proof][sproof] address how many records could change before the gap disappears. These calculations cannot establish that the graders were impartial.

## Three areas of overlap

### Standards coverage · Note 14

[Section 5][section5] cites Anthropic’s estimate that 80–170 items may still be missing from the formal definitions and their accompanying explanations. These are estimated omissions. [Anthropic’s method][estimate] derives the lower end from overlap between two readings and the upper end from deliberately removed items.

[Finding 42](../note-014/readings/README.md) identified a reproducibility problem with the lower end. In [nine of 88 rows](evidence.md#reported-overlaps), the reported overlap exceeds the number of entries on the first list. For [RFC 8452][rfc], the counts are two on the first list, four on the second and three in both. One broad entry might match several narrower entries. Without the matching rule, the table alone cannot reproduce the lower estimate. This observation leaves the upper estimate and the possibility of omissions open.

### Processor tests · Note 15

[Section 4][section4] asks whether a processor model covers behavior seen on physical devices. [Finding 26](../note-015/Processor-review.md) asks whether the model even ran in a particular comparison. For 192 hardware trials and 96 emulator trials reported as shared faults, the comparison skipped the model. Those 288 records cannot show agreement. They also do not independently confirm Symbolic’s hardware claims or contradict an instruction theorem that requires a successful model step.

### Goldreich’s theorem · Note 18

[Section 7][section7] discusses the distance between an existence result and a usable construction. [Anthropic’s README][note18] explicitly describes that distinction and explains the role of Goldreich’s function in the proof. Our [full replay](../FINAL-REPORT.md#goldreichs-theorem) built 1,408 local modules and checked 22 theorem–statement pairs and 134 supporting steps. The [checker passed](../final-review/note18.log#L214). It verified a conditional implication, leaving the premise and practical feasibility separate questions.

## What our audit adds beyond the article

| Finding | Why the distinction matters |
| --- | --- |
| [103 · Zero-space simulation](../v1-audit/163/Review.md) | A literal estimate gives a simulator zero steps to answer a question that depends on the input. A minimum charge repairs the problem. |
| [16 · Verifier inputs](../audit-dec27/Summary.md) | A qualifying verifier can lose its deadline and test name. A separate proof supplies a verifier with enough room. |
| [99 · Empty premise](../v1-audit/187/Review.md) | At one endpoint, no solver satisfies the stated assumptions in the two cost models. The conditional results remain valid. |
| [111 · Proof tables](../v1-audit/184/Shared.md) | On the audited example, acceptable tables for the two verifiers must differ in over 99.9984% of positions. Each verifier may use its own table. |
| [92 · Restricted formulas](../note-160-strict/README.md) | An additional restriction in a remark needs a separate argument. The audit supplies it in Lean. |

For readers evaluating a mathematical claim, the useful test is whether a discrepancy reaches the final conclusion. For readers evaluating a practical claim, it also matters whether the assumptions and model fit the proposed use. This comparison covers the published evidence and the recount below. It does not evaluate cryptographic hardness, reproduce attacks or test deployed implementations.

## Reproduce the counts

From this directory, run the following with Python 3.9 or newer and its standard library.

```sh
python3 recount.py > /tmp/crypto-notes-recount.md
diff -u evidence.md /tmp/crypto-notes-recount.md
```

The script downloads just [designs.csv][designs], [grades.csv][grades] and [clauses.tsv][clauses] at [the audited revision][pin]. It checks their SHA-256 digests, joins 603 unique IDs per CSV and recomputes each grade from the two answers. To use local files instead, add `--source /path/to/crypto-notes` after `recount.py`. An exact match produces no diff. The script treats the recorded labels as input and counts records, including separate entries for repeat submissions. It does not run Lean.

[blog]: https://symbolic.software/blog/2026-12-23-anthropic-crypto-dump/
[section4]: https://symbolic.software/blog/2026-12-23-anthropic-crypto-dump/#4-notes-000003-and-000015-verified-constant-time-code-that-leaks-on-apple-m2-and-amd-zen-5
[section5]: https://symbolic.software/blog/2026-12-23-anthropic-crypto-dump/#5-note-000014-88-standards-in-lean-with-80-to-170-missing-requirements
[section6]: https://symbolic.software/blog/2026-12-23-anthropic-crypto-dump/#6-note-000090-circular-ai-hindsight-wrapped-in-a-lean-proof-of-division
[section7]: https://symbolic.software/blog/2026-12-23-anthropic-crypto-dump/#7-note-000018-public-key-encryption-from-goldreichs-function-that-never-runs-the-function
[pin]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
[data]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/README.md#L7-L24
[instructions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/instructions.txt#L29
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/grades.csv#L183
[two]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/grades.csv#L185
[counts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L47-L60
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Definitions.lean#L58-L65
[paper90]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/tex/hindsight.tex#L3-L5
[scope90]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/README.md#L3-L31
[reclass]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Counts.lean#L18-L19
[sproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Corrections.lean#L122-L132
[sensitivity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L322-L326
[estimate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/SOUNDNESS.md#L107-L111
[rfc]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L43
[note18]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000018-pke-from-three-xors/README.md#L11-L21
[designs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/designs.csv
[grades]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/code/grades.csv
[clauses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv
