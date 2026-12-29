# Which supporting results could a named proof have used?

The checker reads a list of theorems and supporting steps for each project. Being on that list tells us what to check. It does not establish which steps appear in a proof.

Of **5,096 step registrations**, **1,908** refer to files outside the imports of every named theorem in the registering project. This happens in 109 of 130 projects. The count represents 1,907 distinct source locations. A supplementary calculation, an example or a test can be valuable on its own. The number is not an error count.

## A concrete case

[Note 90’s project file][registry] lists eight steps. Four, including a check on the grades, live in [Tests.lean][tests]. The [entry module][entry] imports both the tests and the proofs. The [proof about grader responses][counts] is in a file that imports the statements. There is no import path from that file to the tests. Thus the grade test can be replayed in the same project without being a premise of this proof. [The transcription experiment](090/Review.md) separately checks what data the proof actually sees.

## How we checked this

[The script](check.py) obtains the earlier set of 74 from the [frozen investigation log][prior] and subtracts it from the [204 registered projects][projects]. It checks the source files against the Git objects at the audit revision. It asks [Lean 4.34.1](Headers.lean) to parse imports without elaborating the project code. It resolves each local module in the importing project’s declared dependencies, and uses the [baseline source map][map] to locate declarations. A disagreement about the registration order, a missing file, an ambiguous import, a statement outside the declared trust boundary or an unreachable named statement stops the check.

For each named theorem the search starts at the **file declaring that theorem**, even if the checker loaded it through another file. Walking forward from the proof file through imports and backward from the step file through importers gave identical file counts for every project. The analysis expects ordinary Lean imports and the declaration locations in the baseline map. It does not try to reconstruct elaborated proof terms or determine which accessible definitions were actually used.

| Test | Registrations |
| --- | ---: |
| Theorem has a path to its named statement, allowing an earlier definition in the same file | 1,974 of 1,974 |
| Step outside all named targets in its group, including line order | 2,005 of 5,096 |
| Step outside all named targets in its project, including line order | 1,981 of 5,096 |
| Of those, step in a different file outside every target’s imports | 1,908 |
| Of those, step in a shared file but later than all its named targets | 73 |

The last two rows partition 1,981. The 73 rely on source order as an approximation, since a line number alone cannot model a mutual declaration or generated code. We therefore use only the 1,908 for the headline count. A result registered in more than one project can have a different role in each. The 5,096 registrations refer to 5,081 distinct locations and include six generated sites. The project comparisons always stay within the registering project.

## Reading the [project table](projects.tsv)

Each row counts groups, named theorem registrations and supporting step registrations. The next four fields give the four step counts above. The column `other_paper_specs` counts distinct other paper projects in the statement import closure, excluding shared libraries. Nineteen projects import such modules. The [checker explicitly permits trusted definitions from other papers][trust].

The last column counts how many distinct named targets the [control selection rule][control] selects in one whole-project invocation. It runs three negative controls on the first target of the first group. Those controls are separate from the regular proof checks on all registered theorems. The column records the rule, without claiming to have run 130 upstream builds. The [arithmetic fixture](checker/README.md) exercises the real checker independently of all 130 projects.

## Reproduction

From this directory in a full audit clone, with Python 3.11 or newer, elan and Lean 4.34.1 installed, run the following. Use the pinned source checkout, with its Git history available locally.

```sh
python3 -B check.py /path/to/crypto-notes > /tmp/projects.tsv 2> /tmp/header-check.log
diff -u projects.tsv /tmp/projects.tsv
diff -u header-check.log /tmp/header-check.log
```

[registry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/project.json#L53-L62
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Tests.lean#L1-L30
[entry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Main.lean#L1-L6
[counts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000090-broken-pke-designs/lean/BrokenDesigns/Counts.lean#L1-L19
[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/73235d43c32c967e5b6ec936bb2ab32f3e0b7980/v1-audit/README.md
[projects]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/projects.json
[map]: https://github.com/Deicyde/crypto-notes-audit/blob/73235d43c32c967e5b6ec936bb2ab32f3e0b7980/results/map-all.tsv
[trust]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L11-L19
[control]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/check.py#L171-L187
