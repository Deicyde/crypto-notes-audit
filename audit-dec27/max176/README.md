# Note 176 · Which inputs and which costs are needed?

**Theorems 1.2 and 7.2 survive finding 65.** In the numbered family, keep just one copy of each crossing equation. Set every other input bit to zero, including every equation that reads a loop at two different addresses. A circuit still needs exponential size even if we charge for only the largest linear program, plus one unit per gate. The proof needs the circuit to separate just two specified sets of inputs on this restriction.

[Finding 65](../../model-examples/Loops.md) showed that allowing the extra equations can change the answer. [The earlier proof comparison](../../v1-audit/176/README.md) studied lengths of refutations. This check concerns the *circuit* conclusion. We retain the very same circuit on its original input positions. The cost bound below is a consequence of the proof, with no new defect.

## Which bound is stated?

* [Theorem 1.2][headline] asks for an explicit family of monotone Boolean functions with an exponential lower bound. The [formal version][statements] requires polynomial time and a bound at **every** sufficiently large length. The last value on each positive input must exceed the last value on each negative input. Literal Boolean output suffices.
* [Theorem 7.2][paper] gives size greater than $2^n/4$ on a graph with $n$ edges. The formal statement gives greater than $2^n$. This difference is accounted for by the [node theorem][node]. It allows $4^n$ nodes and up to $4^n$ products per conical step. [The published deduction][deduction] deliberately uses the weaker inequality $4\cdot 2^n\le4^n$ for $n\ge2$.
* [The paper][width] takes $\eta=h/(3d)$, $a=\lg K\ge10^7/\eta$, $b=\lg L\ge10^8 a$. The bit length $t=a+2b$ is at least $6\cdot10^{15}d/h$. This meets the [formal address requirement][setting]. Upstream [Setting.of_blocks](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/NodeTheorem.lean#L21-L29) checks the implication for real $h$. The arithmetic test in Promise.lean treats just the natural-number case. The finite lower cutoff on vertices is automatic eventually at fixed $d,h$. The test is on regular graphs with positive expansion. In particular they are connected after loops are discarded.

Write $S$ for the number of gates, including input and constant gates. Let $D$ be the largest number of constraints **plus** unknowns in any one linear programming gate, or zero in their absence. We obtain

$$3(S+D)>4^n.$$

There is no charge for the wires into a program. The sum of the [wire-free costs][bulk] is at least $S+D$, and the [ordinary size][circuit] is at least that sum. Here $n$ counts all edges of the graph in the formal setting, loops included.

## Why the extra coordinates can be turned off

For every vertex, every tuple of addresses on its crossing edges and each right-hand side, keep one input position representing precisely that equation at that vertex. In the [port representation][ports] give both ends of each loop the same address, making their two terms cancel. Use a fixed choice whenever there are several positions. Distinct crossing equations at the same vertex give different predicates, as can be seen by varying an entry where they differ. The vertex tag distinguishes equations at different vertices.

Fix vertex charges of odd sum. The two test families are as follows.

* For a positive input, select one address and one flip bit on each crossing edge. At each vertex select just the retained equation using those addresses, with right-hand side equal to the charge plus the sum of incident flips modulo two. Its equations sum to $0=1$. Each edge and each flip occurs twice.
* For a negative input, choose a table of bits on each crossing edge. Select **all retained** equations satisfied by these tables. This choice visibly has a solution.

A bit present in the first input and absent in the second must indicate a violation at the vertex owning that bit. This is exactly the leaf condition in the [original reduction][rows]. This time there is no need to select every duplicate. Even an input bit that stays zero can be assigned its ordinary vertex, since the implication is vacuous. The [equation-to-violation identity][violation] uses only crossing edges. The tests therefore allow the original node theorem on the full row and column spaces, including arbitrary ignored loop entries.

## Why summing the program sizes is unnecessary

[The source conversion][quadratic] of a whole circuit to one with fewer wires gives a quadratic upper bound on total size. Using that bound directly would lose a factor in the exponent. We instead apply [the one-gate conversion][merge] inside each step of [the induction on the circuit][induction].

1. Suppose a gate has $j$ earlier gates. Merge wires with the same source, preserving its output for every input and every vector of earlier values. The new local size is at most $1+D+j\le S+D$. The merging lemma also covers infinite values. In particular it groups just the inputs actually used. Adding a dummy input of coefficient zero could change the value at infinity under [the stated convention][infinity].
2. If $3(S+D)\le4^n$, [the gate lemma][gate] applies with budget $4^n$ at every step. Append its covering node and a union node to recover the comparison for the original gate. This uses two nodes per gate, regardless of the number of constraints or summands. One sufficiently large clipping threshold preserves all comparisons because both input spaces and the circuit are finite.
3. The derivation has length at most $2S\le4^n$. If the circuit separates the two test families, its output comparison fails on every row and column pair. This contradicts [the node theorem][node].

One can also count the [displayed product list][products] directly. Use the concrete [factorization through the set of input sources](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Wires.lean#L73-L89). Its existential conclusion bounds total gate size, while the constructed program also preserves the two individual dimensions. Passing from minimization to [the dual](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L52-L58) swaps those dimensions. With $k$ merged inputs and $w$ constraints plus unknowns, the list has $2+3k+w$ entries. The [conical proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Duality.lean#L125-L137) uses the size hypothesis to bound that length in [the inference rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Duality.lean#L41-L48). The other gate types need no such products. This is at most $3S-1+D$, which also covers $2S$ when $S\ge1$. Replacing the sufficient size hypotheses on the conical and gate lemmas by this count gives the written refinement $3S-1+D>4^n$. The Lean induction uses the original sufficient hypotheses and proves the displayed $3(S+D)$ version.

## The explicit family at every input length

[The numberer][number] repeats equations when needed. With $c$ port equations per vertex and input length $m$, the graph side is eventually $a=\lfloor\sqrt{\lfloor m/c\rfloor}\rfloor$, so $ca^2\le m<c(a+1)^2\le4ca^2$. Every port equation occurs, and [the graph][expander] has $n=4a^2$ edges. Consequently the [existing explicit construction][family] gives

$$ S+D>4^{m/c}/3>2^{m/c} $$

at all sufficiently large lengths. The polynomial-time algorithm and monotonicity proof are unchanged. In particular, this conclusion neither charges for a renaming circuit nor assumes that distinct port and crossing predicates agree on all inputs.

## How many tests survive?

Let $v$ be the number of vertices, $r$ the number of non-loop edges and $R=2^t$. On the retained coordinates the test gives exactly

| Positive inputs | Negative inputs |
|---:|---:|
| $R^r\,2^{v-1}$ | $2^{r(R-1)+v-1}$ |

For a fixed address choice, flipping edges realizes every odd right-hand-side vector. The incidence map over the two-element field has image the even vectors and rank $v-1$. To see surjectivity onto that subspace, choose tree edges from leaves to root to correct the discrepancy at each leaf. Even parity corrects the last vertex. Different address choices are visible in the selected equations. Removing any equation from a positive test leaves a consistent system, since the missing right-hand side can be changed to give even parity.

Two crossing tables give the same negative input precisely when their difference is constant on each edge and the resulting edge constants have even incidence at every vertex. Indeed, vary one address at a time at one endpoint in the equality of all incident sums. The kernel therefore has size $2^{r-v+1}$ among $2^{rR}$ tables. Every omitted retained equation has its opposite present, making these negatives maximal **on the retained coordinates**. Maximality need not hold when additional coordinates may be changed.

## Reproduction and scope

With absolute checkout paths, Lean 4.34.1 and Python 3.10 or newer, run

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build LovaszSchrijver.Circuits.Wires
lake env sh "$AUDIT/audit-dec27/max176/replay.sh" "$SOURCE"
~~~

[Peak.lean](Peak.lean) imports the original circuits, wire merger, node rules and one-gate lemma. Its [four reports](expected.log) cover the cost, derivation and contradiction taking the node lower bound as a premise. [Promise.lean](Promise.lean) checks the two input assignments abstractly, including ownership, unused bits, the local list estimate and the integer form of the address estimate after clearing denominators. See the [seven reports](Promise.log). The [runner](replay.sh) also reproduces [five small graph counts](check.log) using [check.py](check.py). These graphs test the combinatorics and need not satisfy the large graph hypotheses. The applications of the original graph theorem, the explicit numbering, the refined list argument and the general counts are written proofs.

[headline]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/intro.tex#L24-L30
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Statements.lean#L63-L74
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/circuits.tex#L13-L22
[node]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/NodeTheorem.lean#L62-L66
[deduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/LowerBound.lean#L79-L90
[width]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/model.tex#L5-L15
[setting]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Formula.lean#L47-L56
[bulk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Wires.lean#L13-L27
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L43-L80
[ports]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L21-L42
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/LowerBound.lean#L51-L78
[violation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/LowerBound.lean#L20-L49
[quadratic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Wires.lean#L91-L106
[merge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Wires.lean#L52-L90
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L142-L161
[infinity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L25-L40
[gate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L115-L140
[products]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Duality.lean#L70-L82
[number]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L88-L105
[expander]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Expander.lean#L14-L32
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L109-L137
