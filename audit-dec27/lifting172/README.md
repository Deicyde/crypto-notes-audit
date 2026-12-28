# Note 172 · Where the extra output comes from

**A direct wiring of the upstream construction can realize at least $2^{\Omega(n^6)}$ truth tables after one layer, starting with the lookup circuit that can realize at most $2^{O(n^3)}$.** This includes the case where the local consistency condition in Theorem 10.3(b) holds. The basic mechanism is visible in the last XOR alone. Four bits intended to define its truth table are freely settable seed bits, so that gate can output either constant. This uses the gates already charged to the construction. Hardwiring the intended constants costs no extra nodes and preserves the switching distribution under the conditions below.

This refines [finding 12](../../note-172/Note-172-review.md). The [earlier test](../switching172/README.md) introduced an extra seed and OR gate. Here we follow an explicit choice of wiring *inside* the upstream proof. Lean states existence and forgets the identities of equal wires. There is no unique circuit to extract from that statement. This review gives a permitted realization and a repair, without claiming that every realization behaves alike.

## Which guarantee is affected?

[Paper Lemma 10.2(a)][paper-switch] and [Theorem 10.3(a)][paper-lift] require equality of the two sets of attainable truth tables. In [Lean’s switching lemma][switch] and [lifting theorem][lift], a projection carries solutions of the original circuit U to the replacement V. That gives inclusion in one direction, as [the authors explain][disclosure]. The paper uses fixed Boolean operations and [decodes every setting of the new seeds][paper-edges].

For any table V can produce but U cannot, the paper’s converse fails for that choice of V. Every CNF that [reduces][reduction] to the constraints of V for that target is satisfiable, so the lower bound on the sizes of its refutations holds automatically.

**Theorem 1.1 survives.** The [proof using the lifted table][hard] discards the projection conclusion of lifting. It needs the size and proof bounds. Independently, [every encoding][encoding] used in [Theorem 1.1][main] reduces to every seeded circuit that fits. If the final CNF is unsatisfiable, V cannot attain that target either. In particular, the all-yes table already has a tiny ordinary circuit. [Theorem 1.2][algebraic] has a separate proof. This confirms the [earlier assessment](../../v1-audit/172/README.md).

## Following the last XOR

1. The [last edge][sink] returns its entry at position zero. Each [entry][entry] ends in an XOR over `Option (Fin q)`. This index type contains `none` even at `q = 0`. The nonempty [fold][fold] ends in a binary operation.
2. [`Builds.binary`][binary] implements a two-input function by branching on each input. Each of four leaves is constant in the intended design. The empty case on line 84 calls `Builds.seed`. Each of the three branch points uses NOT, two ANDs and an OR. This takes 4 + 3 × 4 = 16 nodes within the allowance of 20.
3. The [seed rule][seed] checks that the designed wire ignores the input row. In the [realized circuit][realize], this becomes a seed with no Boolean equation. Its dummy arguments do not force it to zero. The final output gate repeats the chosen entry with an OR.
4. Give every seed the same value c. Each branch now returns c regardless of the test. [`Tail172.constant_tables`](Pin.lean) proves satisfaction for both choices of c for **any** seeded circuit with this physical suffix. It evaluates the preceding gates in order and checks the special rule that the designated output takes its value from the requested table. It does not assume a solution exists.

**How the occurrence choices are made.** [`Builds`][program] records a set of functions, so an arbitrary proof of it does not identify the nodes above. Replay the displayed construction with a fresh node for each `next`, as in [`extend`][extend]. Keep a reference to each subcomputation’s result, including separate copies when their design functions agree. Use the operands supplied to each gate, and choose the result at position zero for the final copy. The [composition rules][compose] concatenate the steps, charge each indexed copy and reuse already available operands. Widening a budget adds no step. Rewriting a wire by equality preserves its reference. These choices witness the earlier-node requirements in `toCircuit`. No uniqueness or optimization of equal wires is assumed. The same design wires and their justifications still give the [key projections][disguise] used in the switching proof.

## A larger separation using the actual lookup table

The free leaves can also make a binary operation copy either argument. This gives an entire collection of new tables, even with the original lookup circuit left untouched.

**A path through the existing gates.** Use position zero of the last edge and let l be its final round. At lane `(none,false)` the [mask][edge] consists of just one pad, since `padsOf l none = {none}`. By [the source wiring][sources2] that pad is the output of a [generator subcircuit][sub] at the sink for index l, with fixed bit label `.inr (0, some (none,false), 0)`. Choose these settings at the indicated ordinary binary expansions.

| Existing computation | What the leaf settings cause it to copy |
|---|---|
| [Singleton mask sum and last row update][rounds] | The sole pad, then the mask argument of the update |
| [Combination of the two halves for `none`][entry] | The updated first half |
| [Final sum over indices][entry] | The item at `none`. At its fold step choose that item. At every other step keep the accumulator. |

The terminal OR copies this result. If the first tested input of a binary expansion carries the desired bit, set leaf $(i,j)$ to i. Otherwise set it to j. All these leaf occurrences are fresh and come after the generator, so the settings coexist and cannot change its evaluation. This changes **only seed values** when exhibiting solutions. The projections and their simplification probabilities still use the original design values.

**How many functions does one coordinate supply?** Use the positive witness $D_0=441(21\cdot274+13)^2$ given by the [group proof][group]. The [masking proof][switch] uses [a family of bits][uniform] that is $D$-wise uniform for $D=D_0 h^4 k^2$. For any D distinct input rows, take the D coordinates consisting of those rows paired with this one bit label. By [the exact definition][kw], every Boolean labeling has positive probability. Some key therefore realizes it. For any such key, the generator’s own [design][sub] has no assumptions. Set each seed of that subcircuit to its designated value at the key. Induction over gates then gives its specified output on every row.

For $d=1$, $h=n$, $k=3n$, fix the positive $C_1$ from [lifting][lift] and take the [original lookup witness][slots] at $t=C_1n^2$. Its [strategy and size bound][strategy] hold for every target, whether its constant leaves are free or fixed. There are at most $2^{|U|}$ possible tables, since one bit per node covers every seed setting. For all sufficiently large n,

$$
|U| \le 84(t+1)(n+1) < D = 9D_0 n^6 \le 2^n,\qquad
(C_1n)^{10}\,84(t+1)(n+1) \le 2^n.
$$

Thus the [single layer][stack] realizes at least $2^D$ distinct full tables, and at least $2^D-2^{|U|}$ are new. This meets the paper’s size ceiling. The [actual application][hard] at depth one also works. Set its external h to n, so the lifting call uses $2n$ in place of h throughout, with $t=C_1(2n)^2$. The same degree comparison holds and the total budget $(Cn)^{25}$ is eventually at most $2^n$.

[`Tap.lean.in`](Tap.lean.in) checks the copy path for any compatible physical gate layout and proves `new_table`. If more rows than U has nodes can be labeled arbitrarily at a single earlier node, a chosen path to the output gives a full table realized by V and missed by U. The proof enumerates candidate old settings, checks they cover every satisfying solution and counts the row patterns. `many_tables` checks the quantitative gap too. It produces a list of distinct new patterns whose length plus $2^{|U|}$ is at least $2^D$, with a full-table witness for each. The identification of the node and path in the published construction, application of uniformity and the asymptotics are written arguments.

This leaves the paper’s existential claim intact. The issue is that this direct choice meets the weaker guarantee while failing part (a), even where part (b)’s consistency test applies.

## A repair that keeps the distribution

[`Pin.lean`](Pin.lean) replaces each designated seed b with an ordinary gate computing `OR(b,b)` on literal constants. The gate numbers, output and size stay the same. [The raw variable type][variables] contains every row at every node, although a seed only reads the all-zero row. Once it becomes a gate, all those formerly unused variables matter.

| Lean check | What it establishes |
|---|---|
| `solutions` | An assignment satisfies the fixed circuit exactly when it satisfies the old one and every raw row at each designated seed has the prescribed value. |
| `same_projection` and `same_law` | If every supported projection sets these rows correctly for every assignment, the identical law still satisfies [`Switches`][law]. Every simplification test is unchanged. The reduction condition follows one constraint at a time. |
| `pins_from_wires` | The [wire formula for the projections][disguise] has this property whenever the designated wires are constant on every design input. |
| `Delivered.rows` and `Rows.decode` | Given the physical copies and correct arrival of the two arguments at each selected position, read those copies to obtain an assignment for U. Seed positions must be stable across rows. The selected output must equal the target. |
| `repair` and `range_gap` | Under those stated hypotheses the fixed layer preserves exactly U’s attainable tables, with the original switching bounds. A constant absent from U separates the fixed and free versions when the original suffix is present. |

For a named separating target, fix the truth tables and initial accumulators in the original [lookup design][slots] while leaving the addresses and enable bits free. Each enabled slot now matches exactly one address. This U attains precisely the tables with at most $2t+1$ yes rows. The [paper uses t slots][paper-slots] and only requires local consistency in Lemma 10.4. The [`realizes_fixed` check](DesignPin.lean.in) preserves the input to [`Slots.strategy`][strategy], hence t-consistency for every target. The same size bound applies and all-yes is impossible for large n. A single free masking layer adds all-yes by `constant_tables`.

**Why the delivery condition is reasonable for this wiring.** Use the [ordinary gate copies and shared seed copies][copies] for the layout. Pin [constant sources][sources], constant leaves and fold initializers in the masking logic. Leave genuine seed copies, key sources and shared seed-position bits free. Use the same physical wire on every use of a given share or pad, including both incoming edges’ use of the target shares. At a seed node use its separate row-independent shares on every outgoing edge. [Inputs and constants use position zero, as does the sink][pointers].

For an arbitrary seed setting, read the resulting shares, noise and pads. Their statistical distribution is irrelevant to this direction. The [entry gates][rounds] now implement the indicated selections and XORs because their truth tables are fixed. Any arriving source row can be written with its value at the selected position and arbitrary decoys elsewhere. For each half of an edge the masks sum to zero in every round, since each pad used appears twice. All lanes of that half undergo the same shift. Thus the first half delivers the source value at the target position, and the noise half delivers zero there. This is the [upstream `Edge.result_eq` identity][edge] on arbitrary arrays. For the last edge the position-zero result feeds the output copy. These are the conditions used by `Delivered`.

[A finite check](edge.py) also tests why physical wire sharing matters. Fixing the pointer shares makes every row of this edge a linear function of the source, noise and pad bits over the two-element field. The script propagates their coefficient vectors, so it checks all assignments of those bits simultaneously. At $q=3$, $m=2$ it matches all four output positions for all 4,096 choices of shares and 109 independently labeled data bits, including unused pad coordinates. Replacing just one use of a pad at the target in the last round with an independent bit changes the target function in every case. This is a diagnostic wiring change, outside the intended construction. These small edge tests impose no switching-lemma size or probability claims. See [the expected results](expected-python.log).

For multiple layers this argument calls for building each next layer around the already fixed predecessor and composing the equivalences. The [stacking proof][stack] can reuse its size and switching steps. Simply changing an arbitrary final circuit after proving the refutation bound would leave open which CNFs now reduce to it.

## Replay and limits

From this folder, with `SOURCE` the absolute path of a clean upstream checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`, run

```sh
sh replay.sh "$SOURCE"
```

The [extractor](extract.py) copies the relevant pinned definitions, uses predicates for sets and expands a set builder. The default replay also checks the finite edge test. The Std run includes the [design checks](DesignPin.lean.in) and [copy and counting proofs](Tap.lean.in). See the [expected](expected.log) and [replayed](verified.log) axiom reports. The direct import run instead includes `same_law` and `repair` against the original probability and [switching][law] definitions. With upstream dependencies available, run

```sh
review="$PWD"
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build CircuitBounds.Seeded.Circuits CircuitBounds.Basics.Switches Shared.Probability.Events
lake env sh "$review/replay.sh" "$SOURCE" native
```

Both runs use Lean 4.34.1 with warnings as errors. The Std run requests 33 axiom reports and the direct import run requests 21. The two runs share 19 checks. See the [direct import log](native.log). The correspondence between the chosen gate occurrences and the upstream construction, verification of the delivery hypotheses for that layout, slot counting, size comparison and application to stacking are written arguments. The checks do not extract a canonical witness, recompile all of note 172 or formalize the full strengthened lifting theorem.

[paper-switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/lifting.tex#L25-L34
[paper-lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/lifting.tex#L40-L51
[paper-edges]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/compiler.tex#L29-L52
[paper-slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/lifting.tex#L92-L99
[disclosure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/README.md#L49-L50
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking.lean#L54-L97
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Basics/Switches.lean#L9-L15
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L83-L102
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L111-L136
[stack]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L53-L81
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded.lean#L13-L15
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Main.lean#L44-L64
[algebraic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Algebraic.lean#L125-L139
[sink]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking/Circuit.lean#L74-L83
[entry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking/EdgeGates.lean#L85-L100
[fold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Wires.lean#L111-L138
[binary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Wires.lean#L74-L109
[seed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Wires.lean#L29-L34
[realize]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Realization.lean#L52-L86
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Programs.lean#L11-L23
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Realization.lean#L24-L44
[compose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Programs.lean#L38-L75
[disguise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Realization.lean#L119-L135
[slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting/LookupTable.lean#L33-L51
[strategy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting/LookupTable.lean#L104-L128
[variables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Circuits.lean#L40-L69
[copies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking/Circuit.lean#L54-L71
[sources]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking/Circuit.lean#L85-L100
[pointers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking/Values.lean#L82-L109
[rounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking/EdgeGates.lean#L18-L78
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking/Edges.lean#L38-L94
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Basics/Projections.lean#L125-L145
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Switching.lean#L46-L60
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Generators/Independent.lean#L88-L116
[sources2]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Masking/Circuit.lean#L26-L52
[sub]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Wires.lean#L140-L153
[kw]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Definitions.lean#L191-L193
