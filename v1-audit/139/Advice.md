# Note 139 · How much can one diagonal entry lose?

**The advice step in [Lemma 20.2][lemma] survives.** Let $H_x$ be the output sign observable on the advice for input $x$. For real weights $\varphi$, write $H=\sum_x\varphi(x)H_x$ and $\gamma=\mathrm{tr}(\rho H)$ for the correlation with advice state $\rho$. Among the ancestors of the output let $m$ count distinct advice qubits and $r$ distinct input bits. In the [two-input wired model][wire] with $s$ gates and even $q\ge2$, the sharp bound for this step is

$$
\max_y \langle y|H^q|y\rangle\ \ge\ 2^{-m}|\gamma|^q,\qquad m+r\le s+1.
$$

The paper uses $2^{-2s-1}$ in [Step 2][paper]. The loss can be exponential in $s$ even with the actual weights from [Theorem 7.4][predictor]. It is paid **once** over $q$ copies. This is the cost of the diagonal selection, with no lower bound implied for a different signed sum that might represent the same correlation more economically.

## An apparent cancellation

With one input bit and one advice qubit, measure the Pauli observable $X$ on input zero and $Y$ on input one. This is a [single legal channel][model]. With weights $1/2,-1/2$, the combined observable is $H=(X-Y)/2$. Its top eigenstate gives $\gamma=1/\sqrt2$, but every computational basis state has bias zero on **both** inputs. Picking a basis state before taking powers would lose the entire correlation.

Also, $\langle0|XY|0\rangle=i$ and $\langle0|YX|0\rangle=-i$. Individual ordered terms need not even be real. The [formal expansion][power] keeps the order, sums over every input tuple and takes a real part. Here $H^2=I/2$ and both diagonal entries work. The [conversion][convert] fixes the weights and a single diagonal index for the full sum before selecting a rounding.

## Counting the advice, including entanglement

Work backward from the single designated output. If $g>0$ gates are in its ancestry, at least $g-1$ of their $2g$ reads are earlier gate outputs, one for every gate except the final one. Thus at most $g+1$ reads can name external sources. For a direct output there is only one source. Deleting a gate outside this ancestry cannot change the outcome even on entangled advice. In the backward calculation its adjoint channel sends the identity to the identity, by trace preservation. Free classical copies can be treated as a single measurement with repeated uses of the outcome. The reduced state $\rho$ on relevant advice can be mixed.

[Lean's unitary model][unitary] instead [writes inputs on zero qubits][write], runs the circuit and pulls back the output sign. Each $H_x$ therefore acts on both the input and advice registers. Following an observable backward through an overlapping gate on at most $k\ge1$ sites adds at most $k-1$ sites, so $m+r\le1+(k-1)s$ in that model. A disjoint gate leaves the observable unchanged. This argument concerns the support of the resulting observable. [Lean keeps the entire local product][support] and [uses a coarser bound][lean] that also pays for the input register.

The input register need not cost any factor. Use the same weighted sum $H$ with the relevant model's observables. Let $J$ append the zero input register to the $D=2^m$ advice basis states. For the paper's observable on advice alone take $J=I$. In either case $\gamma=\mathrm{tr}(\rho J^\dagger HJ)$. For even $q\ge2$ and $p=q/(q-1)$,

$$
|\gamma|^q
\le \bigl(\mathrm{tr}\,\rho^p\bigr)^{q-1}
      \mathrm{tr}(J^\dagger H^qJ)
\le D\bigl(\mathrm{tr}\,\rho^p\bigr)^{q-1}
      \max_y\langle Jy|H^q|Jy\rangle.
$$

Indeed, in an eigenbasis $u_i$ of $\rho$, apply scalar Hölder to the eigenvalues and the numbers $\langle Ju_i|H|Ju_i\rangle$. Each such number raised to the $q$th power is at most $\langle Ju_i|H^q|Ju_i\rangle$ by ordinary convexity in the eigenbasis of $H$. This does not commute compression with taking powers. The prefactor involving $\rho$ is at most one, and equals $1/R$ for the uniform state on a rank-$R$ subspace.

## Attaining the bound with actual gates

Partition the $m\ge1$ advice sites into $a$ nonempty blocks. Let $P$ project onto the states whose measurement in the $X$ basis has even parity in each block. It has rank $R=2^{m-a}$ and every diagonal entry is $R/D$, since every $X$ basis vector has flat amplitudes. Use $\rho=P/R$, or a purification with unused qubits. Every site matters, since flipping its $X$ outcome reverses one test.

The wired circuit outputs the parity of $r$ specified input bits if all tests pass and an independent fair bit otherwise. With $r=0$ use the constant zero on success. Exactly $m+r-1$ gates suffice for $m+r\ge2$. Compute block parities, combine the flags by AND, compute the input parity and apply the final conditional channel. Each binary combination keeps one live output and discards the other. A singleton block can be measured by its consumer. With no input bits the last combination incorporates the fair coin. For a pure entangled example, take all blocks to be singletons, pair up adjacent tests and replace each pair's AND by the test projecting onto $(|00\rangle+|01\rangle+|10\rangle-|11\rangle)/2$. Use the tensor product of these states and the $+1$ eigenstate of $X$ on any leftover site. The rank-one projector still has flat diagonal and each pair uses just one gate.

For weights $\varphi(x)=2^{-r}(-1)^{\sum x_i}$ we have $H_x=(-1)^{\sum x_i}P$, $H=P$, $\gamma=1$ and **every** diagonal of $H^q$ is $R/D$. This attains the mixed-state bound at all these ranks.

The same equality occurs for [the paper's predictor weights][weights]. Choose the parity from any subset of the $N=tw2^w$ bits of the data array $Y$ and ignore the labels. For each fixed permutation, averaging $(-1)^{\langle\pi Y,Z\rangle}$ over $Z$ gives the indicator of $Y=0$. Thus all permutation signs are positive, $H=2^{-N}P$ and $\gamma=2^{-N}$. This is a small correlation, far below the forbidden threshold at large parameters. The example tests the exact loss ratio, without challenging the bound on predictors.

**Unitary check.** With one input bit, apply $V=I\otimes P+F\otimes(I-P)$, where $F$ is the Hadamard gate, and measure that bit. Its sign pulls back to $Z\otimes P+X\otimes(I-P)$. Conjugating by the input flip and taking the signed half-difference gives $Z\otimes P$. Every diagonal entry of every positive even power is again $R/D$. One- and two-qubit gates suffice without extra sites. Change to the block measurement basis and diagonalize $F$ on the first site. The resulting diagonal phase function has a finite real expansion in parity signs. Each nonconstant term is implemented by computing the parity into one participating bit with controlled flips, applying a one-bit phase and undoing the flips. A constant phase is global. Undo the basis changes. This checks realizability without claiming an optimal unitary gate count.

## Replay and limits

Run `python3 -I -B advice.py` and compare [the log](advice.log). The [script](advice.py) checks scaled integer projector and observable matrices for all 31 contiguous block partitions through five sites, four entangled variants and powers $2,4,8,16$. It also checks 6,216 permutation and input-mask pairs by summing over both arrays, and the noncommuting example above. The sharpened estimate and tight examples are written proofs, separate from the upstream Lean results. The [batching argument][batch] already budgets the larger published loss, so this check leaves the main lower bounds intact.

[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L21-L27
[wire]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions/Wires.lean#L20-L40
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L32-L46
[predictor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L19-L31
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L10-L17
[power]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Observable.lean#L104-L121
[convert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/ToSignedSum.lean#L58-L85
[unitary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L26-L38
[write]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Observable.lean#L47-L79
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/LocalOperators.lean#L75-L93
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Observable.lean#L81-L102
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L59-L66
[batch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum.lean#L46-L91
