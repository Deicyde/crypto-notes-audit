# What changes at the edge of each theorem?

Three follow-ups to findings 66–68. Each starts with the definitions in the pinned source, separates alternative readings from the actual statement, and checks what happens to the main result. We found no counterexample to those main results.

## 66 · A query count depends on the available gates

The paper studies pairs of lists of signs with lengths that are powers of two. Two ways of extending its rules to other lengths have different consequences. [Appending plus signs](Forrelation.md) rules out every yes input throughout infinitely many intervals. Copying a block retains the hard instances.

On the original domain, [two calls are sufficient](Queries.md) for worst-case error at most one third. Starting with eight entries per list, two are also necessary. With four entries, one call reaches the threshold exactly if arbitrary initial states are allowed. [The listed gates](Gates.md) can get arbitrarily close with one call, but require two calls to meet it. The lower bound concerns a solver that must work across all promised tables. The paper makes no minimality claim for its separating oracle.

## 67 · Fixing variables can raise five reported sizes

[Equality on two infinite strings](Minima.md) gets reported size zero under five definitions because no finite program suffices. Fix the tails to zero. For every positive number of remaining pairs, all five minima are positive and attained. The proof gives exact values over every field and tracks a related failure in rectangle counts. The actual lower bounds include the finiteness assumptions that exclude this example.

## 68 · Changing the denominator breaks the constant

On three bits, parity gives fractions 3/8 and 0 when counted against the whole cube, but 1 and 0 within two remainder classes. The latter difference exceeds the bound in the source. [The formal bound uses the first denominator](Residues.md). The distinction persists at arbitrarily large lengths.

A separate calculation finds the four symmetric Boolean functions giving the largest correlation in the million-bit example at every degree bound from 16 through 31. A [direct count modulo 96](Winners.md) confirms the Fourier calculation. The comparison against unrestricted functions remains open in the source.

## Reproduction

From this directory or the extracted zip, run the following with Bash, Python 3.11 or later, and Lean 4.34.1 available through elan.

```sh
bash check.sh
```

The script checks the package hashes, runs the three standalone Lean files and six Python programs, and compares their output with all nine saved logs. No third-party Python packages are needed. Lean checks selected identities, implications and finite examples. The general proofs in the reports are written arguments. These checks do not rebuild the upstream projects.

* [Forrelation](Forrelation.lean) · [endpoints and extensions](forrelation_checks.py) · [controlled gate](controlled_h.py) · [allowed probabilities](gate_ring.py)
* [Minimum sizes](Minima.lean) · [finite examples](minima_checks.py)
* [Remainder classes](Residues.lean) · [degrees and correlations](residue_optimum.py) · [million-bit verification](binomial96.py)
