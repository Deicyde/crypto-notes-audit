# Circuit lower bounds · What changes when the input distribution changes?

## Sorting with arbitrary gates

[Note 145](Headers.md) defines one explicit map on raw input strings. Two header bits can change every output bit while preserving both the number of words per block and every key read by both inputs. The word length is logarithmic in the block size at fixed length factor. Over all valid headers the sharp power of the logarithm is 17/16.

There are two different tests of success.

* **Uniform raw input.** A circuit that always returns zeros fails with probability below 2⁻⁵²⁴²⁸⁸ at every input length. The exact maximum occurs in the first length range with any valid headers.
* **Uniform data at a hard header.** For each sufficiently large input length there is one header on which small circuits have exponentially low probability even of getting close to the sorted payload. This remains true if ties are forbidden. The [proof](Headers.md#what-the-lower-bound-still-forces) uses a smaller exponent in the wire budget.

The [transfer review](Transfer.md) traces how the proof reaches the exact circuit lower bound. A [tensor calculation](TensorOrder.md) shows why the subset factors have to be placed back at their original indices. Grouping them literally can give error 1/8 against a bound of 1/32. With the intended order the exact error in that example is 1/4096. The actual construction respects the indices.

## Depth and communication

[Note 146](Hierarchy.md) has separate proofs for the threshold circuit and communication results. The depth-one case of the latter admits no exact inner-product circuit for two or more bits per party. From depth two onward a direct construction witnesses that the lower bound applies to a nonempty class.

[Note 147](Depth.md) requires the actual depth in the numerical lower bound. Three-bit parity has a two-gate circuit. Plugging in a loose depth cap of 200,002 would falsely rule it out. The source states the necessary restriction.

We found no counterexample to the main theorems as written. The stronger conditional error result for sorting is a mathematical deduction from the paper, separate from the upstream formalization.

## Reproduction

Run `bash check.sh` from this folder or the unpacked archive with Bash, Python 3.11 or later and Lean 4.34.1 through elan. The script verifies the package hashes and compares the five runs with the stored logs.

* [Header arithmetic in Lean](HeaderCheck.lean) and [axiom report](HeaderCheck.log) check the exponent and width formulas, parity of the swapped and grouped words, and parts of the probability comparison.
* [Layout and distribution checks](headers.py) · [output](headers.log)
* [Tensor-order checks](tensor_order.py) · [output](tensor_order.log)
* [Communication checks](check_models.py) · [output](check_models.log)
* [Parity and depth checks](boundary.py) · [output](boundary.log)

The general arguments in these reports are written proofs and source reviews. We did not rebuild the upstream Lean projects.
