# Note 171 · Two ways to change a clause

The [random CNF lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/intro.tex#L13-L28) concerns the probability that a random formula is unsatisfiable and has no short, shallow refutation. The proof also uses an intermediate test of how often clauses share variables. The following two changes have different effects.

| Change | What can change | What survives |
|---|---|---|
| [Reorder the literals in one copy of an input clause](Order.md) | At four variables the joint probability of unsatisfiability and passing the intermediate test differs by a factor of 1,024 between the two sampling conventions. | With the same formal hypothesis rule, each individual refutation and its cost are preserved. The probability in the main theorem is identical. |
| [Forbid repeating a literal when writing a hypothesis line](Repetitions.md) | For the fixed three-rule system in the report, the probability in the main theorem rises from 0 to 5,103/8,192 at two variables and eight clauses. | Both lower bounds transfer. The stricter convention removes possible proofs. The probability difference persists at arbitrarily large sizes but tends to zero. |

The second comparison tests a possible stricter reading of the paper. It does not establish that the authors intended to forbid repetitions. Neither example contradicts an eventual theorem.

## Reproduction

Run `bash check.sh /path/to/crypto-notes` from this directory with the source at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Running `bash check.sh` without a path downloads the four required shared modules and the pinned toolchain file. Both modes verify the five SHA-256 digests before compiling the modules in a temporary directory.

Use Bash, diff, Python 3.11 or later and Lean 4.34.1 through elan. Downloads require curl. The checker compares two Lean axiom reports and two Python logs byte for byte. The Lean proofs use the shared definitions of clauses, rules, derivations and refutations. The finite counting and asymptotic arguments are separate. This check does not rebuild Note 171's full Lean project.
