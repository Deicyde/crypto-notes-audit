# Further review of the crypto-notes specifications

[Upstream revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) · 22 December 2026 · Supplement to the [first review](https://github.com/Deicyde/crypto-notes-audit/blob/8769188f22b2f6066659a27e768d7f93e0252703/Specification-review.md)

**The most consequential finding is in note 162.** At a word width allowed by the specification, the final bit of a packed two-bit input is invisible to every program. Lean confirms the identical executions and a sufficient condition for avoiding this loss. A second input issue in note 165 changes which encodings belong to the formal language. The standards table also omits 72 document-level theorem references.

This pass concentrated on input representations, the assumptions exposed by reusable definitions, and the way the standards index counts proof references. I found no counterexample to a main theorem under its stated hypotheses. The checks below do not certify the rest of the repository.

## 1. Note 162 allows a program to lose part of its input

**Confirmed in Lean for the shared execution model.** The [program specification](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Definitions.lean#L120-L136) checks that the word width is at least one and that the bit length `n` satisfies `n ≤ 2^w`. Its packed format prepends a length word to the data. The [input instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L69-L89) use word-sized addresses and reduce the length and every word read modulo `2^w`.

At `n = 2` and `w = 1`, only addresses 0 and 1 exist. The array length 3 reads as 1. The header 2 reads as 0.

| Bits in list order | Packed array | Word at 0 | Word at 1 | Word at 2 |
|---|---|---|---|---|
| `[false, false]` | `[2, 0, 0]` | 0 | 0 | inaccessible |
| `[false, true]` | `[2, 0, 1]` | 0 | 0 | inaccessible |

This is stronger than a single failed read. In `RamChecks.lean`, `packed_collision` proves that **every program, for every time bound and common random stream, has the same entire configuration on these arrays**. The proof proceeds by induction on time and checks every instruction. A deterministic program therefore cannot give opposite verdicts on the two inputs at the common bound for length two. The schedule that chooses width 1 through length 2 and width `n` thereafter meets the numerical guard for every length.

There is a second boundary case. At any fixed width, the bitwise array of exactly `2^w` zero words is indistinguishable from the empty array. Both lengths read as zero and all reads return zero. The same width must be used for both runs. This second example compares different input lengths, whereas the packed example holds at a single length.

**Scope.** Modular reads are [explicitly tested upstream](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Sanity/WordRAMWords.lean#L52-L57). The issue is the use of this interface to represent a complete bit string. The paper's [general model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/model.tex#L25-L28) gives its describing Turing machine access to the original input and requires at least two bits. The separate [Machine wrapper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L25-L39) sizes its words from the encoded array. Neither has the one-bit packed example above. The [program results](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Statements.lean#L66-L87) concern programs satisfying the specified decision predicate. Losing information can exclude programs from that predicate without contradicting the simulation result.

**Proposed change.** Require the encoded length and each element, including the header, to be strictly below `2^w`, or explicitly describe truncated inputs as part of the model. The Lean proof `same_view_injective` shows that under this sufficient bound, two arrays with identical observable lengths and reads must be equal. It does not claim the bound is minimal. The arrays in the regression proof were obtained by direct substitution in the two format definitions. The check imports the shared interpreter but does not rebuild note 162's Mathlib-dependent encoder.

## 2. Note 165 silently ignores a nonexistent accepting state

**Source-level witness, with an independent finite check.** The input `[1, 1, 1, 0, 1, 1]` satisfies the [outer input bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L24-L30). Its [automaton encoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L164-L183) requests a reduction to one state, with one state and one letter in the original automaton, start 0, one accepting ID equal to 1, and no transitions. The only state is 0.

Take both automata to be the same one-state loop with an empty accepting set. They accept the same language. The start matches and there are no specified transitions to check. The acceptance equivalence ranges over actual states, so it checks only whether 0 is in `[1]`. Both sides are false. **The encoded input belongs to `AutomatonReduction` even though its listed accepting state does not exist.**

| Change to a one-state example | Result under the formal predicate |
|---|---|
| List 0 as accepting | Accepted |
| List 1 as accepting | Accepted, with no accepting states |
| Start in state 1 | Rejected |
| Give a transition to state 1 | Rejected |

The [decoder](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L90-L106) preserves that ID, so the [re-encoding check](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Membership.lean#L122-L123) cannot catch it. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L17) describes the problem on automata and leaves malformed strings unspecified. The [reduction construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Equations.lean#L38-L43) uses accepting state 0 in a nonempty state space. This example concerns the exact language in [NaturalProblem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L29-L31) and supplies no counterexample to its complexity bound.

**Proposed change.** Either add `∀ q ∈ I.accepting, q < I.states` and update the membership proof, or document that out-of-range accepting IDs are ignored. The five cases in `dfa_witness.py` enumerate the accepting sets for the one-state, one-letter case and show the effect of the extra check.

## 3. The standards index drops 72 theorem references across 15 documents

**Reproduced from source, with partial Lean confirmation.** The first review identified two ordinary declarations included in the [published count of 4,887](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/DOCUMENTS.md#L12-L21). The same [suffix test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/table.py#L80-L86) also loses shared theorems. It searches each document's own files for text following the word `theorem`, keeps only the final name component, then accepts a clause-table reference if its final component appears in that set.

A reference below is one distinct pair of document and name from rows marked `proved`. Citing the same name in multiple clauses of one document still contributes one reference. A source site is a file and declaration line.

| What the recount measures | References | Distinct source sites |
|---|---:|---:|
| Explicit `theorem` declarations the rule counts | 4,867 | 4,863 |
| Explicit `theorem` declarations the rule skips | 72 | 60 |
| Union of the two groups | 4,939 | 4,911 |

Twelve skipped sites also appear in the counted group through another document, leaving **48 sites absent from the counted group altogether**. Four sites are each counted twice. For example, [FIPS 186](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Fips186/clauses.tsv#L49) and [RFC 8032](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc8032/clauses.tsv#L25) cite the [same declaration](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/theorems/Theorems/Rfc8032/Ed25519.lean#L24). Counting a shared result once per document is defensible if the table states that convention.

Two omissions can be checked directly. [FIPS 203 §2.4.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Fips203/clauses.tsv#L13) cites [loop_cond](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Pseudocode.lean#L19) and [foldl_loop](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Pseudocode/Lemmas.lean#L28). Both are theorems in shared modules. Another [shared theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Pkix/Lemmas.lean#L50) is skipped for [RFC 8410](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc8410/clauses.tsv#L5), [RFC 9881](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9881/clauses.tsv#L5), [RFC 9909](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9909/clauses.tsv#L6) and [RFC 9935](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9935/clauses.tsv#L6).

The 4,887 reported entries break down into 4,867 explicit theorem references, 18 [instances of validity propositions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/theorems/Theorems/Sp800186/BinaryCurves.lean#L21-L42) across the curve files, one definition and one abbreviation. The instances prove [propositions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/theorems/Theorems/Domain.lean#L135) and can reasonably be counted as proofs. Their inclusion depends on a matching name suffix. A further 36 instance references fail the same test. The source scanner also leaves one name unresolved, [GFp2.ext_iff](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9380/claims.lock#L73), which may be generated from the [extensionality declaration](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/theorems/Theorems/Rfc9380/Field.lean#L32).

**How strong is the recount?** All 72 skipped references matched explicit theorem statements. Ten references to seven declarations were independently confirmed as theorems in the compiled Lean subset. The remaining 62, at 53 sites, match fully qualified names in the repository's claim records. Those records corroborate names only. The scanner does not elaborate every module or check every digest. The figures describe the index and give no evidence of missing proofs.

**Proposed change.** Resolve full names in Lean, choose whether proposition-valued instances and generated theorems qualify, and report both per-document references and globally distinct declarations. Until those choices are explicit, 4,911 is a source count under one convention. The evidence includes every source location and citing clause in `omitted.tsv` and the full 5,343-pair inventory in `resolved.tsv`.

## 4. Two serialization and classification edge cases

### The generic list encoder can lose elements

The [unit writer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9420.lean#L46-L47) emits no bytes. The [list writer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9420.lean#L88-L93) prefixes a byte length. As a result, `[]` and `[()]` both serialize to `some [0]`. In `FormatChecks.lean`, Lean proves that **no decoder can recover every list of units from this writer**. Evaluating the repository decoder on `[0]` returns the empty list. Adding an optional tag distinguishes the examples, with `[some ()]` encoding to `[1,1]`.

The law for lists already [requires Occupies](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/theorems/Theorems/Rfc9420/Syntax.lean#L243-L245), which [excludes empty element encodings](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/theorems/Theorems/Rfc9420/Syntax.lean#L15-L17). This is a useful guard to expose in the generic writer's documentation or type. I found no affected concrete MLS message in this check.

### A reserved version value changes the TLS label

The [two version predicates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9846.lean#L299-L310) answer different questions. One tests the highest numeric version. The other tests whether TLS 1.3 was offered. I ran the repository decoder on two synthetic ClientHello bodies using the same pair of checks as the [test runner](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Run/Rfc9846.lean#L505-L508).

| Decoded supported versions | `isTLS13` | `PermittedOffer` |
|---|---|---|
| `[0x0304]` | true | true |
| `[0x0a0a, 0x0304]` | false | true |

[RFC 8701 §2](https://www.rfc-editor.org/rfc/rfc8701.html#section-2) reserves the placeholder and [§3.1](https://www.rfc-editor.org/rfc/rfc8701.html#section-3.1) allows clients to advertise it. The check also proves the example satisfies the model's [advertisement rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9846.lean#L1689-L1690) when the placeholder is marked as GREASE.

The distinction is [documented upstream](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/lean/Standards/Rfc9846/clauses.tsv#L34). [RFC 9846 §4.2.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.2.2) discusses the highest indicated version, while [§9.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-9.2) uses the presence of TLS 1.3 to identify an attempted negotiation. Add the paired example to the [version tests](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/vectors/Rfc9846/text.vec#L215-L223) to discourage using one predicate in place of the other. The table records Lean evaluations of the version fields only. It establishes neither full handshake validity nor an RFC violation.

## 5. Note 204 can assign influence 3 to a constant function

**Independent exact-arithmetic check.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/expanders.tex#L45-L48) uses a dual minimum distance greater than `2d` so that each low-weight character has a unique small representative. The [helper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Definitions.lean#L125-L129) sums over subsets directly and accepts any linear code.

Take the two words `0000` and `1111`, the constant function 1, and `d = 2`. For any coordinate, its singleton has mean sign zero. Each of the three pairs containing that coordinate has even parity on both words, so each squared coefficient is 1. The helper returns **3 at every coordinate**. The three pairs all represent the same constant character. The dual distance is 2, below the required threshold.

I enumerated all 67 binary linear subspaces of length four in `low_influence.py`. At degree two, 61 of the 66 spaces failing the guard had positive influence somewhere for the constant function. The one space passing the guard gave zero. Across degrees one through four, no passing case gave a nonzero result. This finite check illustrates the mechanism, without establishing a general theorem.

The [equivalence proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Influences.lean#L46-L63) and [Theorem 8.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L94-L107) both include the distance guard. Add the assumption to the helper's documentation so readers know when its interpretation as Fourier influence is justified.

## 6. Three further domain checks

These are source-level boundary examples. In each case the cited theorem already restricts the parameters. The smallest change is to state the meaningful domain beside the definition.

| Note | Boundary example | Where the condition is restored |
|---|---|---|
| 199 · [forceProb](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Definitions.lean#L41-L45) | Give one two-point coordinate counting measure. A constant-false function can never be forced to true. The whole space has mass 2, so the formula returns **−1**. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/prelim.tex#L5-L7) assumes probability measures. | [The three statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Statements.lean#L51-L73) require probability measures on every coordinate. |
| 208 · [booleanRadius](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Definitions.lean#L59-L62) | At degree zero, every sign function under consideration is constant. Only the empty Fourier coefficient remains, so the [noisy norm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Definitions.lean#L31-L39) is 1 for every nonnegative radius. There is **no largest finite radius**, despite the definition's description. | [The bounds and equivalence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Statements.lean#L33-L41) start at degree two. |
| 215 · [flow predicates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Definitions.lean#L93-L110) | On one vertex with no edges, the empty integer flow satisfies the edge conditions even for **0 or 1**. The circular predicate and the [paper's convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L42-L46) require at least 2. | The [equivalence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L64-L67) assumes at least 2. The [six-flow theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L95-L97) uses 6. |

## Verification record

The companion archive contains both Lean files, their logs, the finite tests, the name inventory and reproduction instructions. Lean 4.34.1 accepted the regression proofs against unmodified upstream modules. The printed dependencies use only standard Lean axioms and contain no `sorryAx`. The parser outputs are interpreter evaluations. The automaton and influence scripts are independent translations of the relevant formulas. The source-level examples and the links from those examples to paper statements were checked by inspection.

This follow-up reused the first review's 242-module Lean build for the standards checks. It did not rebuild the full Mathlib-dependent projects. No upstream files were changed.
