# Note 173 · No fixed allowance of extra proof depth works for every system

**The number of extra layers really can depend on the rules.** Keep the family of contradictory formulas fixed across proof systems, as in the formal result. Even among complete systems with at most eight rules, each with at most two premises, there is no one depth allowance that gives the claimed separation for all of them. Allowing a different variable renaming and repeated clauses in each system does not evade the obstruction.

[The audit](Frege.md) gives two complementary results.

* With a particular family of complete 16-rule systems, the transition can move by any prescribed even number of layers. The shallow proof needs exponentially many distinct OR subformulas and distinct lines. One more layer gives a polynomial-size proof on the same input.
* A comparison between systems also rules out any uniform allowance for a common family of the specified sizes. A one-way map of variables suffices in the finite comparison.

Theorem 16.1 allows dependence on the system. Its conclusion survives. The paper's separate question about choosing different inputs for each system remains open in this audit.

## Reproduction

Use `bash check.sh` for hashes and finite examples with Python 3.10+. For the [22 axiom checks](Lean.log) follow the [build instructions](Frege.md#reproduction). After preparing the shared dependencies with Lean 4.34.1, run `lake env bash "$audit/check.sh" "$src"` from the pinned project. With the same environment already active use `bash check.sh "$src"` directly.

The replay reads 38 upstream modules from Git at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. It groups the module bodies in dependency order and redirects the first import of [the certificate](Certificate.lean) to that bundle. This tests the actual proof bodies and the audit declarations. It does not perform a full upstream Lake build.
