# Reproducing the follow-up review

Read [Further-review.md](Further-review.md) for the findings and their limits. All source references use [anthropics/crypto-notes at a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). The archive contains the tests and observations. It excludes the upstream checkout and compiled objects.

Run the commands below from this extracted directory. Python 3.11 or newer suffices for the independent checks. Lean commands use the pinned 4.34.1 toolchain. A build may execute imported code, so use an isolated environment with read-only upstream sources, a writable build directory and no network after fetching the sources and toolchain.

## Quick checks

```sh
git clone --no-checkout https://github.com/anthropics/crypto-notes.git source
git -C source checkout --detach a9d52cd52f439085d5bcb306a8c318cd258878e9
mkdir -p check
python3 dfa_witness.py > check/dfa.log
python3 low_influence.py > check/low_influence.log
python3 standards_census.py source check compiled_subset.tsv > check/census.log
for file in dfa.log low_influence.log census.log resolved.tsv omitted.tsv
do
  diff -u "$file" "check/$file" || exit 1
done
```

The two finite scripts use the Python standard library. The DFA script specializes the model to one letter, one original state and one target state. The influence script uses exact fractions on all binary subspaces of length four.

The census scans the `proved` rows from all 88 standards documents. It reproduces the suffix test, then tries a document-qualified name and a shared or explicitly qualified name. It tracks namespaces, strips nested comments for source lookups and preserves line numbers. This is a source heuristic. It cannot infer every generated declaration or resolve arbitrary Lean syntax. The claim-record column checks equality of names only.

- `resolved.tsv` contains every distinct document and name pair. An `in-` prefix means the upstream rule counts it. An `out-` prefix means it does not. The remainder of the label gives the declaration form in source.
- `omitted.tsv` selects the 72 rows labeled `out-theorem`. Paths in either file are relative to `notes/000014-standards`.
- `compiled_subset.tsv` contains the 1,593 relevant matching rows extracted from the build's 41,019 declarations, in the order full name, Lean kind, module. Blank Lean fields in the results mean the name was outside those matches. Omitting the third argument to the census runs a source-only check.
- `census.log` records counts. The Lean classification of counted instances is inconclusive because those modules were outside the build.

## Rebuild the word-RAM check

```sh
export LEAN_BIN="$(cd source/notes/000162-ram-time-in-less-space/lean && elan which lean)"
"$LEAN_BIN" --version
export LEAN_PATH="$PWD/rebuild"
mkdir -p "$LEAN_PATH/Shared/Complexity/Definitions"
(
  cd source/notes/000017-index-of-encryption-and-complexity-notes/lean/shared || exit 1
  "$LEAN_BIN" -j1 -DautoImplicit=false -o "$LEAN_PATH/Shared/Complexity/Definitions/WordRAM.olean" Shared/Complexity/Definitions/WordRAM.lean
)
"$LEAN_BIN" -j1 -DautoImplicit=false RamChecks.lean > check/ram.log
diff -u ram.log check/ram.log
```

The check imports the original word-RAM interpreter. The packed arrays in the proof are concrete substitutions from note 162. No Mathlib installation is required for this step.

## Rebuild the formatting checks and declaration evidence

Continue with the same environment. The separate build script selects the 242 standards modules whose imports it can resolve within the two source trees after omitting Kernel modules. Start with a clean extraction to prevent accidental reuse of other builds. The script skips existing compiled objects.

```sh
python3 build_selected.py
"$LEAN_BIN" -j1 -DautoImplicit=false FormatChecks.lean > check/formats.log
diff -u formats.log check/formats.log
"$LEAN_BIN" -j1 -DautoImplicit=false rebuild/CheckNames.lean > check/decls.tsv
python3 standards_census.py source check check/decls.tsv > check/census.log
for file in census.log resolved.tsv omitted.tsv
do
  diff -u "$file" "check/$file" || exit 1
done
```

`formats.log` begins with two list decoder evaluations and two version checks in a list. Each version result gives the parsed versions, the version label and the offer predicate. The remaining lines and `ram.log` report axiom dependencies for the proofs. The model examples use no external inputs or live services.
