# Finding 57 · The disagreement occurs at an essential wire

The two rules make different decisions inside a circuit that computes the paper’s WIN function. [The construction](Generated.md) reaches the disputed wire after running all earlier deletion steps under both rules. The printed rule drops every score-one row there. The formal rule keeps a fraction tending to one **among those score-one rows**. A positive fraction of the comparison columns survive as well.

The result depends on the denominator. The affected rows can be a large share of one wire’s positive rows and an exponentially small share of all rows. The theorem controls the latter quantity.

## What the examples establish

* [Protection](Protection.md) checks each earlier wire, the input order and the guard conditions that keep the intended rows alive.
* [Mass](Mass.md) gives two stronger examples. The largest disagreement approaches $2^{-w}/8$ of the entire row space, with no opposing columns left. Another keeps opposing columns and changes a fraction of order $2^{-w}/(w^2\log w)$ of all rows. The first figure cannot be used to claim the second example's surviving comparisons.
* [Fragments](Fragments.md) supplies a probability estimate that works under both weighting conventions.
* [Copies](Copies.md) strengthens the lower bound for the original family and derives a larger exponent on a modified family. The latter changes how many copies each layer receives.

The discrepancy affects an actual pruning decision. It leaves the main lower bounds intact. The full monotone Boolean circuit in the example is large. The small prefix alone does not compute WIN.

## Reproduction

Run `bash check.sh` with Python 3.10+ to verify the hashes and compare three exact checks with the stored logs. [Generated](generated.py) tests the local example and prior-wire ingredients. [Mass](mass.py) checks the adaptive suffix and conditional column counts. [Fragments](fragments.py) checks the finite probability argument, successor injections and parameters. The general circuit constructions and lower bounds are written proofs. These tests do not rebuild the upstream Lean project.
