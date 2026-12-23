# Counting resources in Notes 164 and 183

| Question | Conclusion | Evidence |
|---|---|---|
| [Can a read budget replace the entire step budget?](Reads.md) | A single fixed program works for any truth table with one read per bit in the altered model. Even the mean number of draws must be exponential for the paper's function with linear reads and logarithmic other space. | Lean proof of the program, exact finite traces and a written lower bound |
| [Does every sequence of power bases give a language in P?](Bases.md) | Exactly the sequences whose defining polynomials can be computed in polynomial time do. | Written characterization, exhaustive polynomial checks through degree ten |
| [What fraction of a grid is retained, and which cost dominates?](Grid.md) | The fraction is asymptotically smaller than the named power. The dominant cost can switch within the displayed interval. | Written estimates, exact comparisons and polynomial identities |
| [Can one program attain the limiting exponent?](Uniform.md) | Yes for the clique baseline. The formal predicate alone cannot supply the conclusion for general graph tasks, even at this exponent. | Written construction and separation, finite checks |

The main results survive all four checks. Each report links to the relevant definitions and gives the conditions needed for its conclusion. Finding 40 already identified a difference between steps and input reads. The new Lean proof tests a fixed 15-instruction program against the original interpreter.

## Reproduction

Run `bash check.sh` for checksums and four Python 3.10+ standard-library tests. Run `bash check.sh /path/to/crypto-notes` for these and the Lean proof. The latter needs a Git clone containing commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Git and elan with Lean 4.34.1 installed. The driver reads source directly from the commit and uses Std. It does not build the entire upstream project. Each test must reproduce its adjacent log exactly. The general mathematical arguments outside the named Lean declaration are written proofs.
