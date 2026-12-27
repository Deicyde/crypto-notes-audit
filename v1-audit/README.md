# Main-theorem audit for v1.0

**In progress.** The review window runs from December 27 at 16:31:53 UTC through December 29, 2026 at 16:31:53 UTC. The report is due after the window closes. These entries record the work completed so far. Elapsed time does not measure hours of computation.

We are checking whether the formal proofs establish the main conclusions of the papers at [upstream revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). The [opening index](https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/FINDINGS.md) had 92 observations, including disclosed choices and tests on synthetic data. Follow-ups to those observations keep their original numbers.

## Decisions

| Note | Question | What the evidence shows |
| --- | --- | --- |
| [143 · Gate bounds](143/README.md) | Does overlap in #35 invalidate the partition argument? | **No.** The circuit construction gives disjoint rectangles after all. A standalone Lean proof verifies the step from share pairs to inputs. The main bound only needs even coverage. |
| [160 · Circuit size and depth](160/README.md) | Does a less precise reduction invalidate a lower bound? | **No impact on the main proof from #47, #73 or #92.** Two deliberately slow examples meet the formal requirement but exceed the paper’s length limit. The exponents in the main argument absorb every fixed power of the logarithm. The strictly alternating case needs a separate argument. |
| [164 · Branching programs](164/README.md) | Does #40 affect the time bound for guessing a product bit? | **No.** One read can give a tiny advantage at every length. We derive the exact optimum through four reads and check why the theorem covers every fixed positive advantage. |
| [165 · Verifier width](165/Width.md) and [automata](165/Automata.md) | Could #16 or #19 undo the separation? | **No impact on the separation.** One projected certificate works across all tests. Invalid accepting states never appear in the reduction. The upper bound survives the specified repair. |
| [170 · Modular proof systems](170/README.md) | Does doubling the degree in #91 invalidate the separation? | **No.** The proof halves a constant in the exponent. The power of the input size is unchanged and the formula size is included in the simulation cost. |
| [172 · Circuit-size refutations](172/README.md) | Can #12 make the main lower bound vacuous? | **No.** A separate projection prevents false positives when the original formula is unsatisfiable. At a size in range, almost all truth tables admit refutations at fixed sufficient depth in complete systems with false. |
| [173 · Frege depth](173/README.md) | Is the formula the same after repeated lifting? | **New finding #93.** Unused table entries cause additional clauses on later rounds. The clause-count ratio is unbounded. The proof bounds survive by mapping variables in both directions. |
| [174 · Random formulas](174/README.md) | Does #71 affect the lower bound on the length of refutations? | **No.** The proof uses no proof-search algorithm. We checked that sampling allows repeated clauses, the title case has refutations, and the general inequality can become weak near its upper endpoint. |
| [177 · Cutting planes](177/README.md) | Can the row discrepancy in #57 or coefficients growing with the proof length defeat the lower bound? | **No.** The bound on distinct scores still applies. Even a fixed polynomial in the formula size and final line count leaves the exponential lower bound intact. |
| [178 · Graph and string isomorphism](178/README.md) | Does #13 force callers to supply a group parameter? | **A separate argument removes that input.** Computing the least valid bound gives a single algorithm meeting both time bounds. This uses additional published results and does not verify the exact algorithm in the paper. |
| [201 · Delsarte bound](201/Review201.md) | Can extra entries of a sequence change the optimum or its limit? | **No impact from #4.** Lean verified that zero extension preserves the set of attainable sizes at every length. The finite check covered 44 programs and 551 vertices counted by program. |
| [205 · Three-query codes](205/Note205.md) | Does admitting the empty code or changing the randomness model narrow the size bound? | **No impact from #3.** Both directions keep the same constant in the query model. A nonempty example attains both boundary conditions. |
| [214 · List 1-2-3](214/Review.md) | Does the matrix theorem require the same row and column sets? | **Rejected.** That extra restriction fails on a three-by-three matrix. Both sources allow the necessary independent choices. All 19,768 small matrices gave identical sets of witnesses. |
| [215 · Modulo orientations](215/README.md) | Do the tight examples contradict the promise of strong connectivity? | **No.** The strong guarantee has a sharp threshold for every odd modulus at least three. A complete graph separates it from ordinary balance just below the threshold. The small-modulus question in the paper concerns ordinary balance. |
| [219 · Polyhedron diameter](219/README.md) | Can the cycle in #74 defeat the path bound? | **No.** The cycle changes the basis at a single vertex. The proof needs the existence of a short path. The boundary family with as many facets as dimensions has diameter zero. |

## How we decide

A **refutation** requires an example that meets the paper’s actual assumptions and violates its stated conclusion. A **proof gap** requires identifying a missing implication and checking whether a separate argument in the source supplies it. A **repaired mismatch** needs an explicit argument transferring the formal result back to the claim. A **rejected lead** records the hypothesis or proof step that rules it out. We leave a question **open** when the available evidence is insufficient.

The review covers mathematical specifications and their proof dependencies. It excludes cryptanalysis, cryptographic hardness assessments and searches for vulnerabilities. Each decision is limited to the issue investigated. A finite check exercises the interpretation of a theorem. It cannot prove the universal claim. A successful Lean replay is recorded separately when available.

## Work log

**December 27, opening pass.** Compared the four papers above with the definitions and final proof steps at the pinned revision. Re-ran the three finite checks and reviewed the written arguments. No main theorem failed these checks. The reviews link to the relevant source lines. To reproduce a computation, use Python 3.10 or later with assertions enabled in the linked directory and compare the output with its log. No new finding number was assigned.

**December 27, second pass.** Traced the use of the reduction in Note 160 and independently checked the exponent calculation and the two examples. In Note 174 we inspected the final proof, checked its local imports and counted a sampling example exactly. See the linked reviews for reproduction and scope. Neither review reports a new Lean build.

**December 27, third pass.** Reviewed two proof dependencies in Note 165 and checked all 2,044 completions of a family of malformed inputs for alphabet sizes two through ten. For Note 178 we checked the assumptions of two external results, independently reviewed the argument for a single machine and tested six small groups. These follow-ups refine existing entries. We stopped an optional Lean rebuild of Note 214 during dependency loading under memory pressure. Its published comparisons rely on the source and finite checks.

**December 27, fourth pass.** Added finding 93 after checking an explicit satisfying assignment, the clause generator and the size recurrence. The discrepancy changes the named formulas. It does not overturn the hierarchy theorem. Also checked Note 143’s stronger partition property in Lean and traced which part of the lift in Note 172 the main proof uses. The public index now contains 93 observations.

**December 27, fifth pass.** Traced three previously reported differences to the main conclusions of Notes 164, 170 and 177. For Note 215 we compared the strong and ordinary orientation claims, including the effect of #25 on integer flow conversion. Checked 27,126 restrictions of inputs over the four-element field in Note 164 and all orientations of 646 small connected multigraphs plus the complete graph on six vertices in Note 215. Both checks reproduced their logs. These four reviews use source inspection and written arguments, with no new Lean build for those notes.

**December 27, Note 201 verification.** Lean checked [the finite-vector comparison](201/FiniteLP.lean) and the equivalences for the limit and overestimate statements. The [axiom report](201/FiniteLP.log) covers these three results. We did not rebuild the full analytic argument.
