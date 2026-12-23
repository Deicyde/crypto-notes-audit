# Goldreich and two main-theorem follow-ups

December 23, 2026 · [Upstream revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9)

## Do these differences change the main results?

| Review | Conclusion | Evidence |
|---|---|---|
| [Goldreich Q&A](goldreich/README.md) · Note 18 | Theorem 10.2 assumes that a specified function is hard to reverse. The 12 definitions and theorem header displayed in the paper agree with the Lean source. | [Text comparison](goldreich/compare.log) and [registration and imports](goldreich/metadata.log) |
| [Finding 69](goldreich/Endpoint.md) · Note 18 | The formal version of Theorem 29.11(a) excludes the last two values of a parameter allowed on paper. Both applications fit the narrower range. | [All-size arithmetic proofs](goldreich/Bounds.lean) |
| [Finding 56](finding-56/README.md) · Note 211 | The field used at each application is at least 64 times the minimum size the Lean lemma needs. The factor is attained. | [General proof](finding-56/Room.lean) and [8,128 checks](finding-56/parameters.log) |
| [Finding 58](finding-58/README.md) · Note 216 | The same tables can pass one test and fail another. A replacement sequence preserves the bounds needed to cut at most 0.1202 N edges. | [Comparison argument](finding-58/README.md#why-the-compressed-rounds-also-transfer) and [exact arithmetic](finding-58/check.log) |

## Reproduction

Use Git, Python 3.11 or later, elan with Lean 4.34.1 installed, and a clean checkout of the linked revision. From this directory run

```sh
sh replay.sh /path/to/crypto-notes
```

The [script](replay.sh) verifies this directory’s [checksums](SHA256SUMS.txt), compares six fresh outputs to their logs and checks the source formulas, references and numerical inputs for findings 56 and 58. The two Lean files use only the standard library. The source checks read files without running upstream code.

I did not rebuild the three upstream projects. In particular, the Note 216 comparison uses the numerical bounds established by its table checks. The separate reports explain what was proved in Lean, what was compared as text and where the conclusion relies on a mathematical argument.
