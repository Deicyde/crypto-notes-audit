# Three checks on what the Lean statements guarantee

| Note | What changes | What survives |
|---|---|---|
| [160](#note-160) | A machine can print three or five bits for inputs of any length, even though the paper asks for at least as many output bits as input bits. | The main lower bound uses an upper bound on output length. |
| [185](#note-185) | A replacement described as using 255 other entries can read the starting entry 255 times. | Repeated entries are allowed in the paper’s equations and counted by the construction. |
| [195](#note-195) | An integer stored on a pair of vertices with no edge can change whether a sequence passes a boundedness check. | The authors’ example satisfies the stronger requirement. |

These are checks against [revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). [Reproduction instructions](#reproduction) distinguish the extracted source declarations from independent examples.

## Note 160

**Lemma 9.2 loses the minimum output length.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L15-L16) says a machine must turn an input of length *n* into a quantified Boolean formula with at least *n* bits. The formula should be true exactly for inputs the original machine accepts. The [Lean conclusion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L32-L35) requires a closed formula, the right answer and a bound on printing time. It gives no minimum length. The [project notes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/README.md#L49-L52) discuss the looser upper bounds on time and length.

### A machine that meets the checked conditions

Take the problem of deciding whether the first bit is 1. The empty input counts as no. A five-state machine examines just that first bit and prints one of two formulas.

| Example input | Formula | Encoded output | Bits |
|---|---|---|---:|
| `100000` | No clauses, so every clause is satisfied | `100` | 3 |
| `000000` | One empty clause, which cannot be satisfied | `10100` | 5 |

Both formulas have no variables, so they are [closed](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L85-L106). The [tree encoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L25-L33) writes a pair as a 1 followed by its children, and an empty list as 0. The [pair and list rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L98-L105) therefore give those exact strings.

The [Lean check](160/PinnedFloor.lean.in) proves that the same machine works for **every input length**. It halts in at most five steps. The theorem `valid` satisfies the original conclusion with logarithmic exponent zero. The theorem `short_witness` proves the required properties and the failure of the paper’s length condition together for every input of at least six bits. The input language has a one-step alternating decider. For a concrete time bound use *T(n) = n + 2*, covered by the [upstream constructibility result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Sanity.lean#L26-L28) with exponent one.

### Why the distinction matters

A user of the Lean lemma cannot infer that the supplied output is at least as long as its input. The paper asks for the existence of a machine with that extra property. Another machine could meet it, and the authors’ [actual construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Instance.lean#L140-L153) builds [four columns of quantifiers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Instance.lean#L59-L67). Our short machine is a different permitted choice. It does not disprove the paper’s existence claim.

The [next reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L57-L67) carries forward correctness and running time. The proof of [Theorem 1.3(b)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound.lean#L38-L52) uses [the upper bound on how many bits the machine can print](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Timed/Defs.lean#L25-L28). We found no use of a minimum there. A precise fix would be to add `x.length ≤ (encode (Φ x)).length` to the conclusion and prove it for the chosen construction, or label the statement as the part of Lemma 9.2 needed later.

### What Lean checked

The [driver](160/check_pinned.py) reads the pinned Git objects. It inserts the machine, formula, encoding and time definitions and the text of the lemma’s conclusion into the [template](160/PinnedFloor.lean.in). The template supplies compatible definitions for sets, updates and base-two logs using Lean’s standard library. It works for any encoding of variable names because neither formula contains variables. The [log](160/PinnedFloor.log) lists the axioms Lean reports. This check compiles the extracted declarations and example without rebuilding the whole Mathlib project.

## Note 185

**The 255 labels can all point to one entry.** The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/README.md#L31-L37) describes replacing a bit by “the XOR of 255 others.” The [paper’s formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L95-L103) and [Lean implementation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Cubes.lean#L60-L77) give each of 255 nonzero eight-bit labels an offset. The [scattering step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Scattering.lean#L21-L26) adds that offset to the original address.

Choose the allowed value `t = 0` and all eight offset forms equal to zero. Both components of every offset vanish. All 255 terms now read the original bit, and XOR of an odd number of copies returns that bit. This choice belongs to the [enumerated construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Time.lean#L67-L77). The example establishes possibility, with no claim about typical frequency.

The [enumeration](185/cube_offsets.py) also varies the number of independent offset forms from zero to eight with `t = 0`. With seven independent forms the original entry occurs once and each of 127 other entries occurs twice. Those pairs cancel. With eight independent forms all 255 addresses are distinct and different from the original. [See all nine cases](185/cube_offsets.log).

### Four names can leave only two effective bits

Start with the [product equation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/First.lean#L36-L42) at one point, with its starting form zero and both affine factors equal to one. It tests the parity of the bits named by 0 and 1. For each of those bits choose `t = 0` and use just one nonzero offset form, a nonconstant linear function *q*. The [two independent draws](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L121-L124) may coincide.

| Name | 0 | q | 1 | 1 + q |
|---|---:|---:|---:|---:|
| Occurrences in 510 positions | 127 | 128 | 127 | 128 |
| Occurrences after pair cancellation | 1 | 0 | 1 | 0 |

A single edge between the vertices for 0 and 1 is cut exactly when this equation fails. The [Lean specialization](185/RepeatedCorners.lean) proves the identity for every assignment. The [Python calculation](185/ideal_gadget.py) checks all 16 assignments and [compares the costs of the graph the authors actually use](185/ideal_gadget.log).

The [impossibility theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/NoIdealGadget.lean#L27-L45) concerns assignments that can choose each position independently. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L5-L7) explicitly allows repeated variable names. An assignment to a name must give all its occurrences the same bit. The example shows why the distinction matters when reading the phrase “three or more variables” in the [project notes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/README.md#L38). Those notes acknowledge the two-bit exception and say the proof does not use this remark. The [actual graph](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Network.lean#L38-L49) counts multiplicities. The example leaves its main approximation result intact.

## Note 195

**A bound on weights also sees pairs without edges.** The [definition’s comment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Graphs.lean#L51-L54) says numbers stored on pairs without edges play no part. The [local comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Graphs.lean#L56-L60) and [matrix used for rank](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Graphs.lean#L67-L70) both ignore those numbers. The [boundedness test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Graphs.lean#L72-L74) checks every pair.

Consider a fixed graph of two vertices joined by one edge of weight 1. In the first sequence, store 0 on both diagonal entries. In the second, store *n* on both diagonal entries at step *n*. Neither vertex has a loop. The two sequences therefore have exactly the same weighted edges and matrices at every step. Only the first passes the global bound. The [standalone Lean example](195/Nonedges.lean) proves the equality and the different outcomes on this two-vertex specialization. [Lean output](195/Nonedges.log)

The [statement about nonconvergence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L56-L61) asks for the existence of a sequence with that bound. A stronger requirement on this witness still suffices. The authors [prove a bound for every pair](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Graphs/Weighted.lean#L87-L91) and [use it](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L61-L69). The comment could specify that nonedges are ignored by the local and rank comparisons but included in the bound.

## Reproduction

Use Git, Python 3.10 or newer with assertions enabled, and Elan with Lean 4.34.1. From this folder, point the [runner](run.sh) at a clean upstream checkout at the revision linked above.

```sh
sh run.sh /path/to/crypto-notes
```

The runner compares all five outputs with the supplied logs. To inspect the assembled Lean file for note 160, run `python3 160/check_pinned.py /path/to/crypto-notes /tmp/PinnedFloor.lean`. The note 185 Python checks verify selected source expressions and then enumerate the examples. The two Lean files for notes 185 and 195 are independent specializations. They use Lean’s standard library and do not import the full upstream developments.
