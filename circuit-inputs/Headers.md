# Note 145 · Two header bits can change every output bit

**The block length alone does not specify the sorting problem.** At the same input length and with the same number of words per block, changing just two bits of a valid header can complement the entire output. The two cases can even have the same keys wherever both read keys, with no ties anywhere within a block.

There is also a large difference between exact computation and success on uniform raw inputs. For **every** input length, a circuit that always outputs zeros misses fewer than one input in $2^{524288}$. At each sufficiently large length there is a valid header on which even approximate sorting of a random instance is hard for circuits up to the smaller exponent chosen below. Both statements follow from the actual definitions. The paper makes its exact and distributional claims for different functions.

## The sizes that the header chooses

The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/README.md#L5-L11) describes key and word lengths as logarithmic in the block length. The [introduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/intro.tex#L11-L20) clarifies that the length factor is also an input. Use the [paper's parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/function.tex#L6-L13) and [the corresponding Lean definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L55-L88). For $n\ge3$ let $m=\lfloor\log_2(n/3)\rfloor$, $\nu=2^m$. The [two fields](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L116-L134) are $m$ bits each. They represent $a=\log_2 L$ and $j$. When both are positive, put

$$
b=2^{a(15+j)},\qquad W=2^{b+1},\qquad k=3b,\qquad w=128\cdot 2^a b.
$$

Here $W$ is the block length in words, $k$ the key length and $w$ the payload bits per word. A header is valid exactly when $a,j\ge1$ and $4b\le m$. Under those conditions the [whole words fill the payload and the keys fit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Function/Parts.lean#L92-L114). A valid layout has $T=\nu/(Ww)$ blocks.

For fixed $L$ both lengths are logarithmic in $W$. Uniformly across the map's headers, $k=3(\log_2 W-1)$ while

$$
w\le128(\log_2 W-1)^{17/16}.
$$

Indeed $L^{16}\le b$, and equality holds at every $j=1$. The exponent $17/16$ is necessary for a bound on all layouts. The proof of the lower bound [fixes one $L$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/function.tex#L42-L44) before choosing a hard level. That use of logarithmic length is justified.

## Same block length, opposite answers

Fix any integer $p\ge1$. Use the two headers

$$
(a_1,j_1)=(1,1+16\cdot2^p),\qquad (a_2,j_2)=(1+2^p,1).
$$

Each field changes in exactly one binary position. Both values of $a(15+j)$ equal $16(1+2^p)$, so $b,W,k$ are identical. The ratio $w_2/w_1=2^{2^p}$ is even and unbounded. Set $m=4b$ and $n=3\cdot2^m$ so both headers fit. The following choices fix every bit outside the two fields.

1. After the header write the key sequence $1,0,3,2,5,4,\ldots,W-1,W-2$ repeatedly for the larger number of blocks. The other header reads a prefix ending at a block boundary. All keys fit because $3b\ge b+1$.
2. Write the payload $X$ as alternating runs of $w_1$ zeros and $w_1$ ones. Both descriptions sort by swapping adjacent words. With short words this complements every payload bit. With long words all words are identical, so the swap preserves the payload.
3. For the [one-bit version](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/function.tex#L34-L38) choose $Z$ with exactly its first bit set. It also changes value. All remaining bits may be zero.

Thus the input Hamming distance is two, and the output Hamming distance is the maximum possible $\nu$. This does not depend on a tie policy. With $n$ and $W$ fixed, one changed header bit cannot suffice because fixing either positive field and their product $a(15+j)$ determines the other field.

## How often does the full map do anything?

Choose all $n$ raw input bits independently and uniformly. For $m\ge1$ put $H=\lfloor\log_2 m\rfloor-2$. The number of valid headers is

$$
D(H)=\sum_{a=1}^{\lfloor H/16\rfloor}\left(\left\lfloor H/a\right\rfloor-15\right),
$$

with an empty sum interpreted as zero. This counts positive pairs with $a(15+j)\le H$. All such field values fit. There are $\nu^2$ possible headers. On a valid one, the keys determine a permutation of a uniform independent payload, so the output is uniform. Its inner product with independent $Z$ is balanced unless that payload is zero. On every invalid header [both outputs vanish](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L123-L134). Therefore

$$
\Pr[\Phi_n\ne0]=\frac{D(H)}{\nu^2}(1-2^{-\nu}),
\qquad \Pr[f_n=1]=\tfrac12\Pr[\Phi_n\ne0].
$$

The first nonzero case is $m=2^{18}=262144$, where $D(16)=1$. This is the **global maximum** of the failure probability of the zero map, allowing all $n$ in the same length plateau. For $H\ge16$, increasing $H$ by one adds at most $\lfloor(H+1)/16\rfloor$ pairs, at most $H-15\le D(H)$. Each increment of $m$ therefore multiplies $D$ by at most two and $\nu^2$ by four. The remaining factor grows by $1+2^{-\nu}<2$. Smaller $n$, including $n<3$, give only zeros. The sharp maximum is

$$
2^{-524288}\left(1-2^{-2^{262144}}\right).
$$

The [wire model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Definitions.lean#L25-L31) permits constant outputs for free. If a zero-wire circuit uses a raw input as some output, that bit is one with probability $1/2$. Thus the error probability is at least $1/2-\Pr[\Phi_n\ne0]$ by the union bound, which is worse than constant zero. An output pinned to one also does worse. The rarity is a property of the encoding, not an algorithm for sorting valid instances.

## What the lower bound still forces

Here is a quantitative positive result. There are constants $c,\delta,\gamma>0$ such that for every sufficiently large $n$ there is a single valid header for which **every** circuit with arbitrary gates and at most $n(\log_2 n)^c$ wires has probability less than $2^{-\gamma\nu}$ of getting within $\delta\nu$ incorrect output bits. This holds for uniform keys and payload, even conditional on **all keys within every block being distinct**. Any unused bits may be fixed or sampled independently. The proof below extends the paper's [success argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex#L9-L18) and [batched simulation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex#L19-L32).

Take the paper's [hard restriction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex#L1-L8), with $\varepsilon=L^{-15}$, $K=b_t^{c_0}$ and $K=\Omega((\log n)^{c_0})$. Fix $0<c<c_0/3$. Write the wire budget as $A\nu$, so $A=O((\log n)^c)$ and $A\ge1$. First use unconditioned keys. Choose $0<\delta<1/2$ with binary entropy $H_2(\delta)\le\varepsilon/4$. The ball of error vectors of weight at most $\delta\nu$ has size at most $2^{\varepsilon\nu/4}$, since under independent Bernoulli-$\delta$ bits each such vector has probability at least $2^{-\nu H_2(\delta)}$.

Let $P$ be the probability of landing in the ball. Fix any unused randomness to a value preserving at least $P$. There are at most $\varepsilon\nu/4$ gates of fan-in exceeding $q=\lceil4A/\varepsilon\rceil$. Among successful inputs, fix the most frequent **joint** choice of their values and the error vector. Replacing those gates with the selected constants preserves the outputs on this subset, by induction over the gates. Correct the selected output error pattern with at most $\nu$ negations. Exact success is now at least $P2^{-\varepsilon\nu/2}$.

Take $U=2^q$ independent copies. Batch equal gates across the copies as in the paper, hardwiring their truth tables. Each positive fan-in $r\le q$ costs $O(Ur^3)\le O(Uq^2r)$ binary gates. Zero-input gates are constants. Total cost, including output corrections, is $O(U\nu(q^2A+1))<(K-2)U\nu$ eventually. If $P\ge2^{-\varepsilon\nu/2}$, success on the full batch is at least $2^{-\varepsilon U\nu}$, contradicting the success lemma. This proves the first assertion.

Finally the hard block length must tend to infinity. If it stayed bounded on a subsequence, fixed $L$ would leave only finitely many block functions there. Independent binary circuits for those blocks would cost $O(\nu)$ in total and violate the success lemma at $U=1$ as $K\to\infty$. A block has probability of any collision at most $W^2/(2\cdot2^{3b})=2^{1-b}<1/2$. Thus all $T$ blocks are tie-free with probability at least $2^{-T}$. Since $T/\nu=1/(Ww)\to0$, conditioning on this event still gives success below $2^{-\varepsilon\nu/3}$ eventually. Take $\gamma=\varepsilon/3$.

In particular, on uniform raw inputs the full-output error for any such small circuit is at least $(1-2^{-\varepsilon\nu/2})/\nu^2$ for all large $n$, just from the one hard header. The upper bound from the zero circuit differs essentially by the number of valid headers. The worst-case theorem and the near-perfect raw-input baseline coexist.

## Checks

[Exact checker](headers.py) · [log](headers.log). The script counts the headers in both orders, verifies the symbolic size and two-bit identities, and directly sorts 48 reduced layouts with the same block and run divisibility. It checks the probability counts by exhaustive enumeration on short bit strings and the integer Hamming-ball inequality through 1,024 bits. It does not materialize a payload of length $2^{262144}$ or formally verify the general circuit argument.
