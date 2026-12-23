# Majority formulas and perfect matching

Three independent checks of [the pinned notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) found a limit on one proof technique, an exception to an informal description, and two different thresholds for approximation. None invalidates the main theorem it concerns.

## Note 151 · A sharper majority bound

The [face calculation](Majority.md) improves the lower bound for monotone majority formulas to $n^{2.53579}/5{,}800{,}000$. At the original exponent 2.5 the denominator improves from 1,500 to 343. The same argument sharpens the shrinkage exponent. The exact endpoint of this particular way of allocating contributions to squares lies between 2.53579272 and 2.53579273.

A 105-bit example explains the boundary. At exponent 2.5358 the local test falls short by about 0.04 per tight top. The global average has positive slack of more than 2.84. The report identifies the points that make up the difference.

## Note 153 · When can a graph give away a hidden choice?

The [negative graph](Active.md) can reveal the unique active block even if half the blocks are marked. A monotone circuit can detect this from the edges. The report computes the conditional distribution of the location and quantifies three versions of the event. A second circuit shows why the proof must allow rare exceptions, even after accounting for deletions at every gate. The formal lower bound has that allowance.

## Note 154 · How robust is the rank lower bound?

For the complete graph of even order, the answer depends on the permitted errors. Here PSD rank is the smallest matrix dimension in a factorization by trace products of positive semidefinite matrices.

| Perturbation model | Result |
|---|---|
| [Each row is affine in the matching vector](Affine.md) | Every fixed entrywise error below one preserves an exponential lower bound. At an explicit threshold approaching one, a construction needs at most one dimension per edge. |
| [Entries can vary independently](Errors.md) | The minimum PSD rank is eventually exponential exactly when the permitted error is eventually exponentially small. This includes an explicit construction for errors of size $2^{-n/\log_2 n}$. |

[The original witness](Witness.md) explains why the signed entry in finding 39 cannot appear in a PSD factorization. A perturbation can defeat that witness while the rank remains exponential. Keeping only the moments the proof uses improves the certified radius by a factor of $2^{7481}$ at the stated example parameters.

## Reproduction

Run `bash check.sh` here with Bash, Python 3.11 or later and diff. No network access or external Python packages are needed. The script verifies the package checksums and compares all five logs byte for byte.

The scripts certify numerical inequalities, finite examples, distributions and counting identities. The analytic and asymptotic results are written proofs. The review used the pinned Lean definitions and theorem statements without rebuilding the projects. The stronger estimates do not appear in the original formal statements. No claim of priority is made.
