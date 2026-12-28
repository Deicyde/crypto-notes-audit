# Note 139 · How many qubits does free copying cost?

**Four is the smallest register gate width that simulates every circuit of Definition 7.2 gate for gate.** At widths three and two, the optimal worst-case factors are two and three gates respectively. This checks a real distinction between the two models. It leaves [Theorems 1.1–1.3 and 7.4][bounds] intact. We also recover the input-length scope of the paper's Lemma 20.2 below.

## What is counted

In the [paper][paper] and [its detailed rules][detail], a gate consumes two incoming qubits and produces two outgoing ones. Each read of a classical wire gets a fresh copy of its measured value for free. A quantum wire can be read only once. [Lean's wired model][wired] makes this distinction directly. Its probability formula sums over pairs of wire histories, requiring agreement on measured and discarded wires.

In the [fixed-register model][channels], each gate instead acts on at most $k$ existing sites. Remaining sites are untouched. Extra qubits in an arbitrary input-independent mixed state are free. The final output is a fixed list of sites, possibly with repetitions. [Channels][mixed] allow arbitrary complex coefficients subject to complete positivity and trace preservation, as [checked in the shared library][kraus]. These definitions give no permission to store arbitrary real numbers on classical wires or to apply arbitrary nonlinear real functions to amplitudes.

[The stated comparisons][compare] include Boolean circuits in the wired model, [one gate for one gate][bool], and put wired circuits inside [four-site channels][four]. [Dilation][dilation] then gives twelve-site unitaries at the same gate count. [The final proof][final] specializes the bounds to width twelve. It uses the fact that the output bit strings are faithful encodings and every string has a decoding. These facts are explicit in the `Strings` requirement. No gate-width assumption moves inside the quantifier over lengths.

## Exact tests, even with entangled advice

On $t$ independent pairs of input bits, require each indicated tuple for every pair. Each column gives the exact gate cost for the whole task. For the quantum models the same answers hold for exact computation and for success strictly above $1/2$ on every input.

| Outputs per pair | Boolean | Wired | Two-site channels | Three-site channels | Four-site channels |
|---|---:|---:|---:|---:|---:|
| $x,y,x\land y$ | $t$ | $t$ | $2t$ | $t$ | $t$ |
| $x,y,x\land y,x\oplus y$ | $2t$ | $t$ | $3t$ | $2t$ | $t$ |

**Lower bounds.** Make a hypergraph on register sites. The support of each gate is an edge. In any connected component, marginal output probabilities depend only on inputs in that component. Indeed the input density is the tensor product of the input basis state and fixed advice. Taking a partial trace leaves the local input and the corresponding reduced advice. At each step an inside gate acts on this marginal and an outside gate leaves it invariant. The latter follows by cycling the outside Kraus operators inside the partial trace and using $\sum_e K_e^*K_e=I$. This argument requires no independence between components of the advice.

The majority bit at each output site must therefore be its required Boolean function, since correctness of the whole output with probability above $1/2$ implies the same for each bit. The functions are all distinct, so repeating a physical site cannot help. Each AND depends on both its input bits. This puts both inputs, their output copies and any XOR in the same component. A component containing $m$ pairs and $r$ gates of width at most $k$ consequently satisfies
$$
 b m\le 1+(k-1)r,
$$
where $b$ is three or four. Start at any site and traverse overlapping edges, adding at most $k-1$ new sites per edge. For $b=4$, at widths two, three and four the respective integer lower bounds are $3m,2m,m$. For $b=3$ they are $2m,m,m$. Sum over components. The four-site comparison then bounds wired circuits too. In the Boolean model each distinct new output function requires its own gate.

**Upper bounds and optimal simulation factors.** A Boolean gate can retain both inputs and write its answer on a blank third site by a reversible toggle, as [upstream][toggle]. With two-site channels, first copy one classical input, then replace the copy by the answer while retaining the other input. If both arguments coincide, the resulting unary function can be written directly on a blank. Thus factor two is optimal for Boolean circuits at width two.

One wired gate produces both AND and XOR by a classical channel. At width four use the original inputs and two blanks. At width three, write AND and XOR separately by toggles. At width two, copy each input onto a separate blank and apply the two-output classical channel to the copies. All these constructions work independently for each pair.

The same upper factors for **general wired gates** follow by making a fresh basis copy for each classical read and directly consuming each quantum read. This costs at most two copies followed by one channel. At width three, fuse the last copy and channel since they touch only the retained source, its copy and the other operand. Repeated classical reads use the same source. At width four all three operations fit together. Measurements can be deferred because the retained sources are only used as computational-basis controls and are finally measured or discarded. Equivalently, dephasing those controls commutes with each later controlled operation. This proves the matching factors for the entire wired model.

## Six-site unitaries suffice directly

There is a shorter route than first converting to four-site channels. Purify the advice and reserve four fresh zero qubits per gate. For a gate with $q$ quantum reads and $r$ distinct classical sources, $q+r\le2$. For each assignment to the sources, substitute those fixed bits, including repetitions, into the channel's input. The remaining channel goes from dimension $2^q$ to dimension four. [The Kraus bound][kraus] gives at most $4\cdot 2^q$ operators, so an isometric dilation has two output qubits and $q+2$ environment qubits. Extend the isometry from the subspace with four fresh zeros to a unitary on $q+4$ qubits by completing orthonormal bases. Control it on the retained $r$ sources. The total width is at most six. Leave environments unused and defer dephasing as above. This improves a sufficient width. We make no minimality claim for unitaries.

## Does the extra input-length hypothesis matter?

[The paper's Lemma 20.2][lemma] counts gates. [The Lean version][signed] also requires that the input length fit the size budget. For a one-output wired circuit with $s\ge1$ gates, at most $2s+1$ distinct input indices are named by gate reads and the output together. Relabel those indices to make a circuit on at most $3s$ bits. Dropped inputs cannot affect the probability formula because they occur only as fixed input assignments. The [existing twelve-site simulation][law] suffices.

Use the Lean lemma with budget $3s$, the original full input set as $\Omega$, the projection onto named bits as $X$, and the original real weights $\varphi$. The weighted sums in that lemma already run over the full inputs. Precompose its signed sum with the same projection on each copy. [Rewiring][rewire] uses zero Boolean gates and [composition][comp] adds this cost. This gives the printed inequality and size with absolute constant $3\,\mathrm{simulationConstant}(12)$, including when almost all input bits are unused.

## Replay and limits

Run `sh audit-dec27/channel139/replay.sh` with Lean 4.34.1. [Width.lean](Width.lean) checks the Boolean functions, the distinct-site and component implications of a correct local majority, the count from a supplied component traversal and its sum for both families at all three widths. It also checks two elementary width and input-budget estimates. See [14 axiom reports](expected.log). The partial-trace argument giving locality, extraction of traversals from supports, circuit constructions, dilation and transfer to the original declarations are written proofs. The upstream quantum proofs were not rebuilt. The sharp examples use multiple output bits. They do not establish a minimal width for any one of the paper's particular hard tasks.

[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements/Wires.lean#L21-L38
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L7-L17
[detail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L10-L19
[wired]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions/Wires.lean#L20-L65
[channels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions/Channels.lean#L19-L40
[mixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Mixed.lean#L48-L52
[kraus]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Mixed/Dilation.lean#L42-L59
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements/Wires.lean#L13-L19
[bool]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Wires/Boolean.lean#L52-L85
[four]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Wires/FourQubits.lean#L160-L176
[dilation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Dilation.lean#L156-L174
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Wires.lean#L47-L82
[toggle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Closure.lean#L83-L86
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Wires.lean#L32-L45
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L21-L26
[signed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/ToSignedSum.lean#L49-L58
[rewire]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Gates/Rules.lean#L30-L43
[comp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/SignedSums.lean#L59-L63
