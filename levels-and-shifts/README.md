# Which choices affect the result?

These checks concern Notes 141 and 181 at [upstream revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). Both main theorems survive the review. The examples distinguish what the algorithm inspects from what the theorem ultimately guarantees.

## Note 141 · The smaller bound is enough

The [revised proof](Levels.md) closes the gap in finding 37. It proves the threshold printed in Theorem 5.2 by changing what the induction counts. For the parameters of that finding, the upstream proof uses 34,971,608 levels. The paper gives 33,554,756. A further reduction to 33,554,513 follows from the checked argument and a finite count of tables. These are sufficient bounds.

[The seven-variable example](Primes.md) goes beyond the illegal prime limit in finding 38. Of 128 possible assignments none works. At level three, testing modulo 2 alone leaves 211 partial assignments and the procedure accepts. Adding the test modulo 3 deletes all 344 initial assignments in the first round. Both prime limits are legal. This language falls outside the algebraic hypothesis of the main theorem.

## Note 181 · One map can have two matrix verdicts

On a four-vertex graph, a signed matrix representing the identity fails the formal filter for every positive delay. A second matrix representing that same map passes. [The example and general repair](Decision.md) show why this distinction between representatives leaves the existence and decidability conclusions intact.

In a separate two-dimensional enumeration, 944 of 4,530 tuples passing the module test failed the original matrix test. After aligning the delays, both tests agreed on all 4,722 tuples.

## Reproduction

Run `bash check.sh` for the three finite Python checks. Use Bash, diff and Python 3.11 or later. Run the following to include the Lean proofs.

```sh
bash check.sh /path/to/crypto-notes /path/to/mathlib4
```

Use a Git checkout of the source commit above, Lean 4.34.1 through elan, and a built Mathlib checkout with dependencies at [the pinned revision](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml). The replay checks the digest of 8,530 Mathlib source files and uses the supplied compiled Mathlib modules.

For Note 141 the [replay](induction.py) combines 19 upstream modules with the adapted induction and checks both statements against the original definitions. The two additional Lean files are inputs to this replay. For Note 181 the script compiles four original modules from Git and verifies [the example](Representative.lean) against them. Five logs are compared byte for byte in full mode. The prime classification, delay normalization and minimality arguments are written proofs. This replay does not compile either entire upstream project.
