# Library version of Theorem 1.3 in note 165

The public proposition `Speedup` permits a verifier with so few address bits that the machine cannot read the name of the test. It also permits a time argument that gets truncated. The proof's chosen verifier does have sufficient width. These checks concern which witnesses the statement permits.

## Replay

Use the original `crypto-notes` checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9` and Lean v4.34.1, the version pinned by note 165. From this directory, run

```sh
bash replay.sh /path/to/crypto-notes
```

The script builds the unmodified shared `WordRAM.lean` in a temporary directory, regenerates the check there, runs Lean, compares the result's source byte-for-byte against `LibraryCheck.lean`, and removes the temporary directory. The optional second argument `--save` updates the generated Lean file after a successful check. The recorded output in `result.log` lists only standard Lean axioms.

This is a partial build. It imports the actual shared machine semantics, including the instructions, program execution and output predicates. The following definitions are extracted verbatim from the pinned sources.

* Shared `Complexity/Definitions/WordMachine.lean:25–39` supplies `scale`, `Machine`, `wordLength` and `Outputs`.
* `RamLinearTime/Definitions.lean:25–31` supplies `Input` and `Input.length`. The set of strings from line 43 is represented by its membership predicate.
* `RamLinearTime/Statements.lean:41–44` supplies the two verifier conditions. The check ranges over every positive certificate length m, including the length assigned by the statement with C = 1.

The check does not import Mathlib or reprove the real logarithm calculation. The source lemma `certificateLength_le_iff` in `RamLinearTime/Background/Growth.lean:30–32` characterizes the length at C = 1 by `m ≤ q ↔ 1 * t ≤ q * logStar t` for every natural q, given t ≥ 2. The Lean checks `positive_length` and `length_at_16` take this integer characterization as an explicit premise. At t = 16, iterating the binary logarithm gives 4, 2, 1, so log* 16 = 3. The original project's `RamLinearTime/Sanity.lean:16–17` also proves `logStar (tower k) = k`. The integer characterization then forces m = 6.

## What the check proves

Choose M = V = the one-instruction program `[.print 0]` with factor zero, d = 2, K = 1 and C = 1. The initial register contains zero. For any positive step allowance the machine has halted with output `[0]`. Therefore every test rejects and both sides of the acceptance equivalence are false. This is proved for every input and every positive certificate length in `prints_zero`, `admissible` and `bad_witness`.

For the input of four zeros and t = 16, the width is three bits. The library's array is `[4,16] ++ x ++ y ++ [u]`. At m = 6 it has 13 words. The last word, u, is at zero-based index 12. The maximum address is 7.

* `time_read` runs a two-instruction program that reads index 1. It returns 0 for the stored value 16.
* `blind_to_test` proves that varying u has no effect on the entire machine configuration for **every** program, stream, number of steps and six-word certificate.
* `two_valid_tests` instantiates the latter result with distinct permissible test names 0 and 1 and the same valid certificate. The input arrays really are different.

The statement can expose the conditions `1 ≤ C`, `t < 2 ^ w` and `x.length + m + 3 < 2 ^ w`. The strict bound on the total length keeps both the addresses and the array length itself representable. In the existing construction, `RamLinearTime/Speedup.lean:72–76,88–102` already provides a positive C and the `short` and `word` inequalities needed for these conditions. This finding does not refute the existential theorem or the time separation.
