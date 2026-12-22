# Crypto Notes specification audit

An independent, AI-assisted review of the Lean specifications in [anthropics/crypto-notes at `a9d52cd`](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9), dated December 22, 2026. The review asks whether the formal statements capture what the papers and standards say.

**[Read the findings](Specification-review.md)** · [Inspect the six Lean proofs](SpecChecks.lean) · [Reproduce the checks](REPRODUCING.md) · [Download the evidence](Review-evidence.zip)

## Main findings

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

The [evidence archive](Review-evidence.zip) contains the current review package and its own checksums. The same material is browsable here, with the package instructions under [REPRODUCING.md](REPRODUCING.md). The [repository checksums](SHA256SUMS.txt) cover this published layout.
