# Note 220 · Can an original and its mirror have disjoint supports?

**Yes, on a state attaining equality in [Theorem 1.1][main].** Two of the four originals are perfectly distinguishable from their mirrors in the fixed bases, for every repetition count. The construction works. It needs equality of entropies between the halves and a separate bound for pairs across the halves. We also checked a difference in scope. The paper gives marginal estimates on 1,655 sets of tested systems per half. Lean retains 48. The same proof covers the larger list.

## A tight test with complex amplitudes

Form an equal **superposition** of eight words indexed by three bits $x,z,w$. In each word give all six $a$ systems the value $2x+z$, all six $b$ systems the value $w$ and all sixteen $c,d$ systems the value $x$. Use computational basis states except at $a_1,c_1,c_5$, where value $j$ is represented by

$$
f_j=\big(|2j\rangle+i(-1)^j|2j+1\rangle\big)/\sqrt 2.
$$

The $f_j$ are orthonormal, and every $f_j$ is orthogonal to every $\bar f_k$. The spaces at the three exceptional positions have dimensions 8, 4 and 4 respectively. The other $a$ systems have dimension 4, all others 2.

A cut of this pure state has one bit of entropy per bit recorded on both sides. Indeed, group the eight terms by those shared bits. For each assignment the remaining sums factor across the cut, and distinct assignments give orthogonal vectors on each side. The Schmidt weights are uniform. This proves that all 172 directed conditional entropies in the penalty vanish. On the four originals $I(c;d\mid b)=I(c;d)=1$ and the other terms of ZY vanish.

All [spectral windows and ties][windows] fix the repeated input, so the [flattened vector][flatten] is unchanged. An extra [purification][purify] of this pure input factors off. Each tested family has marginal equal to its support projector divided by $r_v$. Thus the [test][test] acts on the input by $K^{-2(s_v+1)}$. With [half-sizes][layout] $3,3,4,4$, the product acts by $K^{-36}$, where $K=2^{N\eta}$. This follows the explicit choices in the paper.

## What gluing and discarding do

The [glued registers][gamma] are $c_5,c_6,d_5,d_6$. For one repetition write the input as $2^{-1/2}\sum_x |u_x\rangle |g_x\rangle$, with $g_x$ the word on those four registers and $u_x$ the normalized sum over $z,w$ on the rest. Both pairs are orthonormal. The [glued vector][glue] before the test scalar is

$$
\tfrac12\sum_x |u_x\rangle |\bar u_x\rangle .
$$

Its squared length is $1/2$. Without complex conjugation the contraction would vanish since $f_x^T f_y=0$ at $c_5$. With all tests and $N$ repetitions the squared length is $K^{-144}2^{-N}$. The [norm estimate][length] applies to this algebraic contraction. A [physical projection][projection] onto a **unit** Bell vector on the two copies of the glued space, starting with normalized inputs, succeeds with probability $2^{-N}/32^N$ because that space has dimension $32^N$ on each side.

[Lean][bell] keeps a unit Bell vector as a tensor factor. This preserves the algebraic length. The [two independence cuts][cuts] include both halves of that factor. The marginals, the agreement pairs and the [final restriction][restrict] include neither. Keeping just one side would add $5N$ bits here. For a Hermitian matrix $R$, swapping the halves of its vectorization conjugates the vector. The two reduced density matrices on corresponding sets are therefore complex conjugates in these bases and have the same spectrum. [Lean uses this symmetry][symmetry] and applies $C\otimes\bar C$ in [moving the cut][move].

After normalization and restriction to the eight originals and mirrors, the untouched spares distinguish all the following alternatives. The state is a uniform mixture of 32 words with independent fair bits $x,z,w,z',w'$,

$$
(a,b,c,d)=(2x+z,w,x,x),\qquad
(a',b',c',d')=(2x+z',w',x,x).
$$

The mirror encodings are conjugated. Thus $a_1$ and its mirror have orthogonal supports, as do $c_1$ and its mirror. This is basis dependent. Before restriction, the entire mirror half has entropy 1, rising to 3 on adjoining the original $a_1,b_1$, since the other unprimed spares distinguish $x,z,w$. Both agreement pairs have entropy 1. The second sample is conditionally independent of the first given $x$. These are exact per-repetition values for all $N$.

## Which sets actually enter the proof?

[Section 7.2][layout] specializes [Lemma 6.3(i)][lemma] to the twelve listed label sets. For each participating label choose one tested position out of three for $a,b$, and one or two out of four for $c,d$. With [the given sizes][sizes], the count per participating label is $\sum_{j=1}^{s_v-2}\binom{s_v}{j}=2^{s_v}-s_v-2$. This gives $3,3,10,10$. [Naming.Shows][cuts] keeps the original alone for $a,b$ and any nonempty subset of the first two positions for $c,d$, giving $1,1,3,3$. Write $p$ for the choices at each of $a,b$ and $q$ for those at each of $c,d$. Summing the corresponding products over the [twelve label sets][needed] gives

$$
2p+2q+p^2+4pq+2pq^2+p^2q^2.
$$

The values at $(3,10)$ and $(1,3)$ are 1,655 and 48 respectively. For example $\{a_2\}$ appears only in the larger list.

The [construction][transfer] still works for every larger-list choice. The reserved row and the desired set meet the same families. In each participating family their union occupies at most $1+(s_v-2)$ tested positions. A free position therefore exists, precisely the [interchangeability condition][swap]. All selected positions avoid the glued registers. The same two norm estimates and [mirror argument][both] apply to this same state, without choosing a new state for each set. The [second-sample proof][copies] uses only originals and first spares, so the narrower record suffices for [the main result][final].

[The additional Lean proof](Coverage.lean) verifies both error estimates on one state whenever each represented family leaves two tested positions unused. The count above checks this for the wider list.

[The exact check](mirror.py) uses Gaussian integers with common normalization factors removed. It verifies the one-repetition contraction, all 172 directed terms, the four indicated cuts and all 256 restricted marginal matrices against the proposed mixture. It checks flat spectra by $rM^2=(\operatorname{tr}M)M$ for each nonzero positive matrix of predicted rank $r$. It also enumerates all 16,384 subsets of the tested systems and checks the free position for every required transfer. [Output](mirror.log) reproduces with `python3 -I -B mirror.py`. The general arguments above are written proofs.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L28-L35
[windows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/norms.tex#L86-L104
[flatten]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L11-L22
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/equality.tex#L50-L58
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L86-L98
[gamma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L41-L45
[glue]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L24-L36
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L103-L116
[bell]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Gluing.lean#L23-L45
[cuts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L48-L61
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L195-L213
[symmetry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Systems/Doubling.lean#L59-L73
[move]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Gluing.lean#L166-L179
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L124-L133
[needed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L14-L28
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L190-L206
[swap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/EqualityTest.lean#L20-L25
[both]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L245-L259
[copies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L61-L83
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L53-L68
[sizes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L73-L84
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L23-L27
[purify]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Systems/Entropy.lean#L105-L115
