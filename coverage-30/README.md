# Proof records for the remaining 30 projects

We located **474 named results, 474 distinct statement locations and 474 proof declarations**. The Lean guides give a direct name for 434 of the results. For the [other 40](Lookup.md), the guides give naming rules that account for 30, describe nine tests collectively and leave one proof outside the stated rule.

These are the 30 projects marked “Imports only” in the [first follow-up](https://github.com/Deicyde/crypto-notes-audit/blob/53792cd6a595ab5a0f2369bb7230074a5038c131/followup-130/README.md). We checked what the documentation says is covered and where to find the declarations in [the pinned source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). **This review leaves the mathematical claims open.** We did not replay the proofs, judge the specifications against the main theorems, evaluate attacks or assess cryptographic hardness.

## Where the guide can mislead a reader

* **[Note 35](035/Review.md)** gives two prefixes for the row covering Remarks 9.3 and 9.4. Applying the rule produces two names. The registry has three. The middle name contains an extra `uniform`. The proof has a declaration and a registration. Adding its full name to the guide would close the gap.
* **[Note 117](117/Review.md)** says up front that the project proves the theorems of both parts of the paper. A qualification near the end explicitly excludes Theorem 8.7 and Lemma 8.9 and points to alternatives. A reader quoting the opening alone could overstate coverage. The review records the exclusions and leaves the adequacy of the replacements open.
* **[Note 131](131/Review.md)** lists files that develop the arguments for eight of twelve entries. The final registered declarations for those eight are in `Main.lean`. The review follows two examples through both files.

A count of registered results cannot measure how much of a paper was formalized. [Note 107](107/Review.md) gives five registrations for three corollaries. [Note 186](186/Review.md) puts three parts under one registration. A printed result can also appear as a supporting step, as [Proposition 5.2 in Note 101](101/Review.md) does.

## Project records

Each review follows specific examples. The first index in each row gives source locations for **every** named registration. The second lists the paper’s numbered items and the explicit references we found to them. The two indexes count different things.

| Note | Review | Registered results | Named in guide | Printed items |
| ---: | --- | ---: | ---: | ---: |
| 35 | [The two prefixes miss a third declaration](035/Review.md) | [29](035/guide.tsv) | 16 | [37](035/printed.tsv) |
| 36 | [Two check groups share one statement file](036/Review.md) | [18](036/guide.tsv) | 18 | [12](036/printed.tsv) |
| 37 | [Four items in Section 6 have two verification roles](037/Review.md) | [13](037/guide.tsv) | 13 | [13](037/printed.tsv) |
| 46 | [Two paper theorems account for four named proofs](046/Review.md) | [8](046/guide.tsv) | 8 | [27](046/printed.tsv) |
| 52 | [The references to Theorems 6.1 and 6.3 have different roles](052/Review.md) | [6](052/guide.tsv) | 6 | [21](052/printed.tsv) |
| 55 | [The final row of the guide spans both check groups](055/Review.md) | [8](055/guide.tsv) | 8 | [55](055/printed.tsv) |
| 60 | [Two references to Theorem 5.1 point to separate results](060/Review.md) | [5](060/guide.tsv) | 5 | [5](060/printed.tsv) |
| 61 | [Six names in the row for Remark 9.1](061/Review.md) | [13](061/guide.tsv) | 13 | [22](061/printed.tsv) |
| 62 | [Reconstructing the five numerical cases](062/Review.md) | [20](062/guide.tsv) | 15 | [15](062/printed.tsv) |
| 63 | [Numerical variants and three names missing from the guide](063/Review.md) | [48](063/guide.tsv) | 32 | [22](063/printed.tsv) |
| 80 | [The eleven rows of the result table](080/Review.md) | [21](080/guide.tsv) | 21 | [45](080/printed.tsv) |
| 83 | [Two model tests are counted as named results](083/Review.md) | [18](083/guide.tsv) | 18 | [14](083/printed.tsv) |
| 92 | [Where the shared proof is recorded](092/Review.md) | [12](092/guide.tsv) | 12 | [22](092/printed.tsv) |
| 93 | [What each of the two registered groups covers](093/Review.md) | [15](093/guide.tsv) | 15 | [22](093/printed.tsv) |
| 95 | [Five additional tests outside the main table](095/Review.md) | [32](095/guide.tsv) | 28 | [43](095/printed.tsv) |
| 97 | [The statement table also names two supporting tests](097/Review.md) | [14](097/guide.tsv) | 14 | [8](097/printed.tsv) |
| 98 | [The thirteenth registered result is below the table](098/Review.md) | [13](098/guide.tsv) | 13 | [28](098/printed.tsv) |
| 99 | [Verifying the naming rule across all eleven statements](099/Review.md) | [11](099/guide.tsv) | 11 | [16](099/printed.tsv) |
| 100 | [File names alone do not identify the proof](100/Review.md) | [16](100/guide.tsv) | 16 | [54](100/printed.tsv) |
| 101 | [Two tests and one supporting proposition change the count](101/Review.md) | [17](101/guide.tsv) | 15 | [23](101/printed.tsv) |
| 102 | [Eight targets and two files with the same name](102/Review.md) | [8](102/guide.tsv) | 8 | [19](102/printed.tsv) |
| 107 | [Three corollaries have five named entries](107/Review.md) | [15](107/guide.tsv) | 15 | [28](107/printed.tsv) |
| 111 | [Which claims have printed theorem numbers?](111/Review.md) | [12](111/guide.tsv) | 12 | [39](111/printed.tsv) |
| 117 | [An omitted citation, an imported proof and a named result](117/Review.md) | [32](117/guide.tsv) | 32 | [31](117/printed.tsv) |
| 130 | [A guide row can cross the registry boundary](130/Review.md) | [8](130/guide.tsv) | 8 | [12](130/printed.tsv) |
| 131 | [Eight proof locations need one more lookup](131/Review.md) | [12](131/guide.tsv) | 12 | [13](131/printed.tsv) |
| 137 | [A forward reference and two entries for Corollary 11.2](137/Review.md) | [11](137/guide.tsv) | 11 | [15](137/printed.tsv) |
| 138 | [One two-part theorem and its two corollaries](138/Review.md) | [14](138/guide.tsv) | 14 | [20](138/printed.tsv) |
| 186 | [Three parts in a single registration](186/Review.md) | [10](186/guide.tsv) | 10 | [13](186/printed.tsv) |
| 200 | [Three named statements appear below the table](200/Review.md) | [15](200/guide.tsv) | 15 | [1](200/printed.tsv) |
| **Total** | [All counts](summary.tsv) | **474** | **434** | **695** |

## Reading the evidence

**Registrations.** The 33 check groups in the 30 project files list 474 entries under `theorems` and 1,091 supporting entries under `steps`. We checked both lists against the [earlier inventory](../results/map-all.tsv). The detailed name and header checks cover the 474 theorem entries. The registration counts include tests.

In each `guide.tsv`, `guide_line` points to one matching line in the project's `lean/README.md` and `registry_line` to the name in `lean/project.json`. The last two columns give repository-relative paths and line numbers. Each row needs its own statement and proof location. Several rows can share a guide line.

A direct match means the guide contains the proof name without its namespace, the proposition identifier as written in the theorem header, or a final proposition name unique among the project's registered entries. The search includes code examples. A blank first cell means none of those names matched. In 18 of the 40 blank rows a short name such as `.Sized` or `.Numerical` occurs but is ambiguous. The [lookup table](Lookup.md) records the interpretation from each individual review.

**Headers.** [Headers.lean](Headers.lean) uses Lean's parser on copies of the declaration headers with the bodies replaced by placeholders. It checks the forms of the proposition and theorem declarations. [check.py](check.py) compares the identifiers with the registry and the earlier inventory, accounting for the namespace patterns in this snapshot. The script checks for a compatible name in scope. It does not run Lean's name resolver or type checker on these declarations. A matching header alone cannot tell us whether a statement expresses the paper's intended claim.

**Printed references.** In each `printed.tsv`, `tex_site` is relative to the project's `tex/` directory and `pdf_page` counts physical pages from one. The script follows TeX inputs in order and pairs numbered environments with the PDF's numbered destinations. It checks for a heading of the expected kind and number on each destination page. The 695 items include definitions, examples and remarks. This check covers labels and locations only.

The last two columns list guide lines and sites in files containing registered statements, with paths relative to `lean/`. A dash means no match. The scan counts occurrences of a single explicit label such as “Lemma 8.9” anywhere in these files, including comments. It does not expand abbreviated lists, ranges or section references. An occurrence is a citation, which by itself does not establish a correspondence with a particular proof.

All 542 local references in the guides and 273 in the statement files matched a printed number and item type. Two other references explicitly cite outside works, in [Note 35](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000035-sparse-lpn-search-to-decision/lean/SparseSearchToDecision/Statements.lean#L156) and [Note 83](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000083-merkle-optimal-ideal-cipher/lean/MerkleOptimal/Statements.lean#L41). We excluded those from the local counts. The check also matched the project names in the 30 documented checker commands and verified the destinations of 313 local inline links in the upstream README files.

## Reproduce the checks

Use a Git clone of this audit that includes commit `53792cd6a595ab5a0f2369bb7230074a5038c131` and a separate checkout of Crypto Notes at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. The script reads the original worklist and inventory from the audit commit and checks the upstream files it reads against the pinned Git tree.

Run from this directory with Python 3.11 or later, Git, elan with Lean 4.34.1, and Poppler's `pdfinfo` and `pdftotext` on the path.

```sh
python3 -B check.py /path/to/crypto-notes > /tmp/coverage-30.log
diff -u check.log /tmp/coverage-30.log
```

The default run checks the tables against the sources and compares the generated indexes with the committed copies. The [saved output](check.log) includes four parser controls and the report link checks. The individual readings and classifications are editorial judgments. The script verifies the underlying names, counts and locations.
