# Reproducing the note 172 review

Read [Note-172-review.md](Note-172-review.md) first. The audited [upstream commit](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) is pinned by the extraction script. The included files run without a checkout. They need Lean 4.34.1 with its standard library and Python 3.11 or later with no additional packages.

## Replay

From this directory, with Lean 4.34.1 on your path, run

```sh
set -eu
lean --version
lean -j2 -DautoImplicit=false LiftingCheck.lean > fresh-lean.log
lean -j2 -DautoImplicit=false SizeBounds.lean > fresh-sizes.log
python3 -B slots_test.py > fresh-slots_test.log
python3 -B circuit_test.py > fresh-circuit_test.log
for test in lean sizes slots_test circuit_test
do
  diff -u "$test.log" "fresh-$test.log"
done
```

The expected proof logs contain no admissions or extra axioms. These commands replay the review's independent checks. They do not rebuild the upstream research project.

## Inspect the excerpts

To regenerate the first Lean file in a scratch copy of this archive, point the following commands at a clean checkout of the upstream commit.

```sh
cp LiftingCheck.lean before.lean
python3 extract.py /path/to/crypto-notes
diff -u before.lean LiftingCheck.lean
```

The extraction script reads source as text. The generated file records the line range of every excerpt and expands one set comprehension. It supplies the usual set-as-predicate convention, a natural-number notation and a list-of-literals abbreviation in place of Mathlib and the shared imports. The appended `Body.txt` holds the review proofs. Upstream excerpts are covered by the included MIT license.

## What the Lean statements mean

- `Audit.small_strict` and `small_reduces` compare a gate fixed at one with a gate controlled by a free seed. This minimal example establishes the direction of the projection. It has no size or consistency claim.
- `Audit.Slots.local_consistency` handles the all-yes target using the two hypotheses of `LocalData`. The report checks those hypotheses against the explicit slot circuit. `Audit.Table.cannot_mark_all` counts distinct addresses.
- `Audit.Override.separation` gives the two-node extension using named wires. `Audit.Join` is a more general extension with a second programmable circuit. Relabeling their wires by consecutive gate numbers is an ordinary circuit construction described in the report.
- `Audit.Contract` parameterizes the consequence on formulas. To specialize it, take the claim on a constraint system P to mean that for every Boolean clause formula Φ on the same variables with `ofCNF Φ = P`, for every required decidable equality instance, the actual Frege bound holds for Φ. Then `inherits` uses only composition. `universal` uses the fact that a satisfiable P meets this claim by soundness, which is the argument in `any_bound`. Size is accounted for separately.
- `Audit.Table.every_target` proves the Boolean expression realizes any target. The assignment of individual gate variables follows by ordinary evaluation of the acyclic circuit. `LiftingAudit.sizeBounds` and `twoNodes` check the size arithmetic.

The small Python circuits illustrate the logical mechanisms, independent of the large parameter bounds. The C values in the numerical smoke tests are examples, with no claim that they are the constants in the original proof. The general inequalities are quantified over C in Lean.
