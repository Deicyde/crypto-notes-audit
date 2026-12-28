# Note 139 · Does a long input break the one-bit simulation?

**No.** The [paper's Lemma 20.2][lemma] allows any number of input bits. The [upstream Lean lemma][original] requires at most $s$ bits for a circuit of at most $s$ gates. [Cone.lean](Cone.lean) proves the result for unitary gates with the length condition removed. The constant changes with gate width. The [earlier comparison](../../audit-dec27/channel139/README.md) explains how the paper's [wired model][wired] fits, via four-site channels and twelve-site unitaries at the same gate count. This replay covers the unitary step.

**Impact on the main result.** The [predictor proof][use] already computes an input length of $4tw2^w$ and uses a budget of $4d^Ktw2^w$. Since $d\ge1$, the original lemma applies. [The deduction of Theorem 7.4][finish] needs no change. Inflating the budget to the input length for arbitrary circuits would lose the paper's guarantee, since one may append any number of unused bits.

## What Lean checked

Fix $k,s\ge1$ and a [width-$k$ unitary circuit][unitary] of at most $s$ gates with one output bit. For a finite set of indices, an arbitrary input map $X$ and real weights $\varphi$, let $\gamma$ be the weighted sum of the output biases at those inputs. For $q=2^{j+1}$, `audit_signed` obtains a [signed sum][signed] bounded pointwise by one with

$$
\text{size}\le C_k ks q\log_2 q,\qquad
\sum_{\omega_1,\ldots,\omega_q}\left(\prod_i\varphi(\omega_i)\right)
 P(X(\omega_1),\ldots,X(\omega_q))\ge 2^{-C_k ks}\gamma^q.
$$

Here $C_k=5(4^{k+1}(8k+20)+k+7)$ is the [upstream constant][cost]. The map may send several indices to the same input. `audit_mean` gives the version for uniform averages.

1. **Trace one output backwards.** Start with the measured bit. A gate disjoint from the current set commutes with the observable and cancels against its adjoint. Each remaining gate adds at most $k-1$ sites, since at least one site is already present. In `audit_cone` the resulting operator acts on at most $1+(k-1)s$ sites in total, counting both data and advice.
2. **Write only the relevant data.** The [paper][prepare] starts from used wires. [Upstream Lean][writes] writes every input before [restricting the product][restrict]. To justify changing the order, `audit_slice` expands the expectation with classical input $a$ as $\sum_{u,v}\overline{\psi(u)}M_{(a,u),(a,v)}\psi(v)$. For an operator supported on the selected sites, `audit_agree` shows that changing the other data bits to zero preserves this expression. The advice amplitudes can be entangled across the boundary. No advice qubits have been reset.
3. **Count the factors.** The circuit and its reverse, the preparations and their reverses, and one measurement cost at most $m=2ks+3\le5ks$ local factors. `audit_small` uses the original restriction argument to retain at most $km$ sites. The [power, rounding and path count][tail] now apply with $ks$ in the size estimate. This pays the exponential loss just once.

## A sharp test for the support count

Take $r=1+(k-1)s$ independent data bits. Starting with one running bit, each of $s$ reversible gates adds $k-1$ fresh bits into it modulo two, leaving those bits unchanged. This computes parity and meets the support bound. Give each string its uniform probability times its parity sign, so $\gamma=1$. Padding with independent ignored bits changes neither value. On $q$ copies, positive correlation is required with parity on $M=rq$ distinct bits.

Even with summation bits, a [binary circuit][binary] for the two outputs of the signed sum needs **at least $M-2$ gates** for positive correlation. Fix all summation bits. If a data bit reaches neither output, averaging that bit gives zero for every setting. In the graph upstream of the two outputs, let $g$ count gates and $l$ distinct leaves. There are at most two connected components and $2g$ incoming edges counted with multiplicity. Thus $g+l-2\le2g$ and $M\le l\le g+2$.

At equality the graph consists of two disjoint trees. Every leaf is a required bit, leaving no room for constants or summation bits. The [output convention][signed] gives an enable bit times a sign. Summing over $z$ unused bits and dividing by $2^e$ multiplies this by $2^{z-e}$. Since $e\le z$, boundedness forces the multiplier to equal one for a nonzero output. Parity on the enable tree is balanced, so a zero-or-one enable has absolute correlation at most $1/2$ with it. The sign tree contributes at most one.

For $M\ge3$, take the first bit as enable and complement the parity of all remaining bits for the sign. The last binary gate can absorb the complement. This reaches $+1/2$ with $M-2$ gates. For $M=2$, two raw taps give $-1/2$ in the nonzero case and the best zero-gate value is zero. In every case, exceeding $1/2$ needs $M-1$ gates, and computing parity with constant enable attains one at that cost. This example does not establish a need for the logarithmic factor.

[Exhaustive enumeration](parity.py) starts with the input bits and constants, allows all sixteen binary functions with shared intermediate values, tries every ordered pair of output wires and chooses the smallest admissible normalization exponent. The [exact extrema](parity.log) cover $M=2,3,4$ and all $0\le z\le M-2$. The odd case tests the boundary between the two behaviors even though $q$ is even. The graph argument is written separately from the Lean proof.

## Other checks and replay

- [Advice](Advice.md) gives an example attaining the full $2^{-m}$ loss for $m$ active advice bits when choosing a diagonal entry.
- [Rounding](Rounding.md) gives a positive correlation of $804259071/70368878395456$ for which reusing the draw for the adjoint gives a weighted mean of zero. The proof separates the occurrences.
- [Batches](Batches.md) computes two-list correlation $1/2$ versus $(17/32)^2$ from independent predictors. The proof uses the direction that survives this improvement.

Run `sh replay.sh /path/to/crypto-notes` with Lean 4.34.1 and an absolute `LEAN_PATH` for the upstream Mathlib build. [The extraction script](observable.py) reads the pinned Git objects and groups 61 module bodies into two imports, preserving their order. [The replay](replay.sh) checks the [Lean output](Cone.log) and four exact Python logs. The proof-value traversal checks reachability among 30 selected declarations at each of the two upstream and two new roots. All 32 axiom reports use only propositional extensionality, classical choice and quotient soundness. This is a scoped build. It shares the original simulation after the support reduction and does not rebuild the entire note.

[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L21-L27
[wired]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L10-L17
[prepare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L32-L50
[unitary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L26-L38
[signed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L96-L104
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/ToSignedSum.lean#L49-L63
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/ToSignedSum.lean#L34-L47
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/ToSignedSum.lean#L63-L95
[writes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Observable.lean#L47-L79
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Observable.lean#L81-L102
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum.lean#L46-L91
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum.lean#L106-L132
[binary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Bits.lean#L43-L55
