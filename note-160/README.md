# Note 160 · One bit of advice hidden in the input layout

**A fixed processor can decide any property of input length if someone else chooses whether each memory cell holds one input bit or two.** This includes properties that no Turing machine can decide. The program never has to read an input bit.

The [introduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/intro.tex#L34-L44) describes a lower bound for quantified Boolean formulas (QBF) in terms of a uniform processor and a short word length computable in linear time. Following its reference to [Theorem 10.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L23-L39) reveals a separate requirement on the number of input bits stored in each cell. The [Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L44-L68) include it too.

| Claim | Which functions must be constructible? | Effect of this example |
|---|---|---|
| General simulation, 10.3(a) | Word width w, input bits per cell k, and time t, within O(n + t^(3/4)) | Removing k alone makes this simulation claim false. |
| QBF lower bound, 10.3(b) | Both w and k in linear time | The example fails to decide QBF. It shows why the introduction describes a larger machine class. |
| Textbook word RAM corollary | w in linear time, with one input bit per cell fixed | The layout cannot carry extra information. |

Both numbered theorems retain their hypotheses. No counterexample to either is established.

## Why uniformity leaves room for advice

[Definition 10.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L31) requires the same processor for every word width. The [start map](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L110-L158) receives k directly. A processor can be uniform even when k is uncomputable.

Take w(n) = 2⌊log₂ n⌋ + 2 with w(0) = 2. For any set A of input lengths, set k(n) = 1 for n in A and 2 otherwise. Both choices fit in memory. The processor starts with the low bit of k and keeps it forever. The entire decision is correct at time zero. The two layouts act as one externally supplied answer bit per length.

[Ram.lean.in](Ram.lean.in) constructs one particular set A that defeats every proposed program to compute the layout and every proposed deterministic or alternating decider of this language. It assigns each machine a distinct test length and chooses the opposite answer there. The [numbering of deterministic](Number.lean.in) and [alternating machines](Alternating.lean.in) uses their finite transition tables. The proof includes machines with arbitrarily large running times.

Each test length supports [two closed formulas](Formulas.lean.in) with opposite truth values. They differ in which variable is universally quantified. The processor must get one wrong at every such length. This explains the limit of the example for QBF.

## Which parts Lean checks

* [Uniform.lean.in](Uniform.lean.in) constructs a 512-state Turing machine with zero work tapes. It implements the exact tuple of five maps required by Lean's `IsUniform` on all encoded arguments. The paper requests each map separately. For that interface, counting out a word of zeros with the appropriate low bit uses at most logarithmic work space in the width.
* [Relaxed.lean.in](Relaxed.lean.in) constructs an eight-state machine printing the time bound 2. Its theorem `altered_fails` takes the constructibility of w as its sole mathematical hypothesis. Even an arbitrary proposed alternating time bound fails once only k is dropped from the list of required constructors.
* [The width lemmas](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Textbook.lean#L57-L62) provide constructibility and subpolynomial growth. The replay script checks their source statements. Lean checks the width expression at b = 2 by definitional equality. We rely on the upstream proofs of these lemmas without rebuilding them.
* The [original lower-bound proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/LowerBound.lean#L90-L108) actually computes k on the length of the reduced instance. It cannot directly use the relaxed hypothesis.

## Follow-up on finding 47

[The earlier example](../scope-checks/README.md#note-160) shows that the statement of Lemma 9.2 permits a constant-length reduction on a simple language. The concrete construction already gives at least **32(n + 2) + 3 bits** on inputs of length n.

The [reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L33-L40) takes r = (c+1)(T(n)+1) with T(n) ≥ n. The [table](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Referee.lean#L13-L64) has N = (r+1)(⌊log₂ r⌋+2)+2(r+1) rows. The [four columns](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Instance.lean#L55-L63) contribute 4NB quantifiers. Covering an alphabet with a Boolean coordinate requires at least one bit, so B ≥ 1. Each entry costs at least two bits. [Floor.lean.in](Floor.lean.in) checks this calculation against the prefix and tree constructors, abstracting over naming and the matrix.

The [multitape proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound.lean#L38-L52) uses an upper bound on length. The [RAM estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/LowerBound.lean#L24-L36) takes a maximum over every length up to the upper bound, including zero. Neither argument depends on the missing floor.

## Reproduction

Run from this directory with Lean 4.34.1, Git and Python 3. The upstream clone must contain commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

```sh
python3 -B ram.py /path/to/crypto-notes > /tmp/note160-ram.log
diff -u Ram.log /tmp/note160-ram.log
python3 -B check.py /path/to/crypto-notes > /tmp/note160-floor.log
diff -u Floor.log /tmp/note160-floor.log
```

The [RAM runner](ram.py) can also save the assembled Lean file to an optional second path. It extracts the encoders, RAM, Turing machines, alternating machines, time classes and QBF definitions from Git. The standalone checks use predicates for sets, a pointwise function update, and a list sum for a finite range. The processor ignores the initial memory. The [layout log](Ram.log) and [prefix log](Floor.log) list only standard Lean axioms.
