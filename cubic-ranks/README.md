# Finding 49 · No edge weights are needed, at any prime

**Two graphs on 1,176 vertices have exactly the same local views through five steps and different adjacency ranks over every field.** Every vertex has three neighbors. The graphs are simple and bipartite, and removing any two vertices leaves them connected.

At a chosen vertex, take everything within five edges, remember which vertex you started from, and retain all edges inside the neighborhood. Count how often each such view occurs. The counts agree even with the two sides colored. At six steps there are 16 more views with exactly 66 vertices in graph A than in graph B.

| Field | Rank of A | Rank of B |
|---|---:|---:|
| Characteristic three | 836 | 834 |
| Any other characteristic | 838 | 836 |

[Both graph listings](tables.txt) use one line per left vertex, numbered 0 through 587 in order after each heading. Each line lists its three right neighbors, also numbered 0 through 587. For the full adjacency matrix give right vertices numbers 588 through 1175 by adding 588 to these entries. Put a one at each listed pair and its transpose, and zero elsewhere.

## What persists for arbitrarily large neighborhoods?

The finite pair illustrates the effect. A difference of two alone would vanish after dividing by a growing vertex count. The [proof for a fixed prime](Cubic.md) uses Note 195 to make the difference proportional to graph size. It also proves that maximum degree three is the smallest possible for this phenomenon.

The [simultaneous construction](AllPrimes.md) goes further. One pair of sequences has identical local counts to increasing radii and different limiting normalized ranks in **every positive characteristic**. Independently for each prime one can prescribe convergence or nonconvergence, retaining those local counts. The separate sequences for a single prime can be regular towers of covers. The simultaneous construction uses connected mixtures and makes no such tower claim.

The [original graph corollary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/consequences.tex#L13-L23) uses unweighted graphs in characteristic two and integer labels for the extension to all primes. Finding 49 concerns the treatment of labels on missing edges. Here the graphs are unweighted throughout. This is a written strengthening, with no change to the original theorem.

## Reproduction

Run **bash check.sh** with Python 3.10 or later. It verifies checksums and replays three standard-library checks.

* [cubic.py](cubic.py) constructs the equations and computes ranks by modular elimination. [Expected output](cubic.log).
* [splice.py](splice.py) checks connectivity after deletions, neighborhood isomorphisms with multiplicities and ranks on both the original and joined graphs. [Expected output](splice.log).
* [witness.py](witness.py) reconstructs both published listings and shows that radius six is the first distinction. [Expected output](witness.log).

The finite replays test the constructions. The all-fields calculation for the pair and the asymptotic conclusions are mathematical arguments, without a new Lean formalization.
