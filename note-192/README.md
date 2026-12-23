# Note 192 · One enormous variable name and two varying runs

## What the sparse fix misses

Finding 54 showed how to bypass an enormous scan. [Following one name to the output](Names.md) reveals a separate cost. For the one-term polynomial $x^{64}$, a single variable index takes **5,420,468,292,299,013,564 bits** in ordinary binary, about 678 decimal petabytes. Enumerating only the names that occur still leaves that number to be written.

The Lean check traces the name to an actual output constraint for any multiplication gadget. The exact bit count comes from separate integer interval calculations. We never allocated the number. A dense renaming changes the identifiers and preserves the represented problem. The theorem requires computability, so the output cost does not contradict it.

## How little of the input needs to change?

The undecidability proof fixes a hard instance once and then varies a numerical constraint. The giant-name problem arises when compiling a polynomial. It does not arise anew at each input to this last step.

* [A two-marker test](Equalities.md) replaces general linear length constraints by fixed pairwise equalities between variable lengths.
* [Two varying runs suffice](TwoRuns.md) even with the alphabet, variables, order and pairwise equalities fixed. Only two blocks of repeated letters change, one per side, and both have the same length. One varying block cannot work under these restrictions, since equality of the total lengths would determine its length.

These are written deductions from the pinned results. The standalone Lean files prove the word identities used in them.

## Reproduction

Use Bash, diff, Python 3.11 or later and Lean 4.34.1 through elan. Run `bash check.sh` for the two standalone Lean proofs, the binary-length calculation and the word enumeration. These four checks need no source checkout.

For all five checks, run the following with [the source checkout](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) and a built Mathlib checkout with its dependencies. The [upstream pin](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml) specifies revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
bash check.sh /path/to/crypto-notes /path/to/mathlib4
```

The [replay](replay.py) compares the original declaration files to the commit and checks a combined SHA-256 digest of 8,530 Mathlib source files. It uses the supplied compiled Mathlib modules. It combines selected upstream definitions and proofs into one compilation with the audit lemma. This does not rebuild the entire project or its dependencies. See [the exact scope](Names.md#lean-replay). All logs are compared byte for byte.
