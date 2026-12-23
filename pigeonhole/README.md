# Note 170 · What degree and proof size are really needed?

The [formal proof uses degree two](Locality.md) in a step where the paper needs only one. Its pigeonhole conclusion holds. A new Lean lemma recovers degree one directly and reduces the graph-parity bound from four to two.

The degree measures which functions on partial matchings may be used to substitute for variables. Degree one suffices on an ordinary grid. Splitting its crossings into pairs of degree-three vertices makes two necessary. The two graphs can both be taken under the theorem’s actual hypotheses.

| Report | What it establishes |
|---|---|
| [Locality](Locality.md) | A sharper conversion lemma and five applications in Lean. |
| [Planar obstruction](Planar.md) | A written proof that the split grid admits no degree-one interpretation, using crossing parity. |
| [Cover](Cover.md) and [Crossings](Crossings.md) | Quantitative lower bounds on how many degree-four vertices a planar graph needs to admit such an interpretation. |
| [Gates](Gates.md) | A lower bound counting only distinct ordinary binary gates. It also identifies a difference between parity and odd moduli when a rule may have arbitrarily many premises. |

The planar arguments and the extension of the proof-size bound are written proofs. The [core Lean log](lean.log) and [span log](span.log) cover the conversion and applications, two algebraic parity facts, and two dimension lemmas.

## Reproduction

Run `bash check.sh` with Python 3.10 or newer to check all hashes and replay the four standalone tests. For the complete replay use Lean 4.34.1 with the dependencies of upstream commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Set `HERE` to the absolute path of this evidence folder and run from the root of the pinned checkout.

~~~sh
cd notes/000017-index-of-encryption-and-complexity-notes
lake build FregeModP.LowerBounds.Pigeons FregeModP.OtherModuli.Partitions FregeModP.OtherModuli.Tseitin FregeModP.Background.Formulas
lake env bash "$HERE/check.sh" --lean
~~~

With the same toolchain active and matching compiled dependencies on `LEAN_PATH`, use `bash check.sh --lean` directly. This checks all six logs, including the axiom reports for 11 Lean declarations. It does not rebuild the complete upstream project.
