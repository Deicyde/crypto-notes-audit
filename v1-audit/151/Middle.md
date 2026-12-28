# Note 151 · Does the printed even-dimensional estimate suffice for majority?

**Yes.** The [printed Corollary 8.3][paper] applies only in sufficiently large even dimensions and compares two layers around the middle. The [Lean statement][statements] covers every dimension and every interior jump. We proved in [Lean](Middle.lean) that these statements imply each other. We also derived [Theorem 1.2][majority] directly from the printed estimate and [Theorem 3.1][shrink], including odd lengths. The derivation never needs a common restriction rate for different functions.

## What is being compared?

Write $L$ for ordinary formula size and $L^\oplus$ for size when a leaf may compute a parity. A [jump at $k$][jump] means that **every** input of weight $k-1$ has a different answer from **every** input of weight $k+1$. There is no symmetry requirement on other layers.

* In print, for some $c>0$ and $N$, a jump at $r$ on $2r\ge N$ inputs forces $L^\oplus(f)\ge c(2r)^2$.
* In Lean, for some $c_2>0$, a jump at any $1\le k<n$ forces $L^\oplus(f)\ge c_2\min(k,n-k)^2$. This implies the printed statement with $N=2$ and $c=c_2/4$.

For the other direction, take $B=c^{-1}+N^2$. In every even dimension a middle jump gives $r^2\le B L^\oplus(f)$. For $0<2r<N$ both layers exist and different answers require at least one leaf. For $r=0$ the left side vanishes. For larger dimensions a bijection to the numbered coordinates preserves weights and maps [each parity to one parity][substitution].

Now suppose a restriction fixes $a$ ones and $b$ zeros. Whenever $a+r\le k$ and $b+r\le n-k$, keep $2r$ free coordinates and set exactly $k-r-a$ of the other free coordinates to one. Set the rest to zero. A weight $j$ on the kept coordinates becomes $k-r+j$ on the original cube. Each parity restricts to a parity or its complement, so

$$
r^2\le B L^\oplus(f|_\rho).
$$

With no bits fixed and $r=\min(k,n-k)$ this proves the forward implication with $c_2=1/B$. The proof `audit_equiv` uses the new `audit_extend` and `audit_embed`. The embedding adapts [the original construction][embed] while keeping $B$ arbitrary.

## Apply shrinkage at the actual length

The [original argument][original] reduces general jumps to a smaller even cube. For strict majority on $n\ge2$ bits we can apply shrinkage immediately. Set $k=\lfloor n/2\rfloor$, $m=\max(a,b)$ and $r=\max(0,k-m)$. If $r>0$ both inequalities above hold. Otherwise the bound on $r^2$ is automatic. The extra one in $n\le 2r+2m+1$ accounts for odd lengths.

Let $p$ be the probability a coordinate stays free and $t=(1-p)n/2$. Then $0\le pn\le 2r+1+2(m-t)$. Squaring and using $(u+v)^2\le2u^2+2v^2$ twice gives

$$
(pn)^2\le 8r^2+4+16\big((a-t)^2+(b-t)^2\big).
$$

Each count has mean $t$ and variance at most $n$ by independence across coordinates. The counts need not be independent of each other. Adapting [the variance calculation][variance] gives, for **every** $p\in[0,1]$,

$$
(pn)^2\le 8B\,\mathbb E L^\oplus(f|_\rho)+36n.
$$

For large $n$ take $G=(\log_2 n)^{2/10^6}$, $\varepsilon=1/G$ and $M=2^{\varepsilon^{-400000}}=2^{(\log_2 n)^{4/5}}$. [Shrinkage][shrinklean] supplies a rate $1/M\le p\le1$ at which the expectation is at most $p^2 L(f)/G+M$. [Eventually][gain] $n\ge(16B+72)M^3$. Even at the smallest permitted rate,

$$
8BM+36n\le (8B+36)nM\le (pn)^2/2.
$$

Cancellation gives $n^2 G\le16B L(f)$. The remaining lengths at least two have $L(f)\ge1$, so decreasing the conclusion's constant once covers them all. At zero and one the formal gain is zero.

This argument uses the center of the cube. For [a jump at one quarter of the dimension](Survive.md), the expected restricted cost can be exponentially small before centering. The original proof handles that case in the correct order.

## Which steps were checked independently?

* `audit_transfer` takes the two stated estimates as hypotheses and proves the exact upstream `FormulaBound`. It uses supporting facts about substitution, random restrictions and growth. It does not invoke the proofs of either estimate.
* `audit_bound` discharges both hypotheses with the [original middle estimate][mid] and the original shrinkage proof. It shares the underlying approximation and spectral arguments with [the upstream conclusion][result]. Separate written checks examine [the cost of substituting parities](Norm.md) and [cancellation in the spectral argument](Waves.md). Their new estimates are outside the Lean proof.
* The [transcript](Middle.log) records a traversal of proof bodies in the combined module and our file. We asserted inclusion or exclusion of 28 selected declarations at each of four roots. The original proof reaches 19 of them and the new unconditional proof reaches 17, with 12 in common. The new proof bypasses all seven selected upstream lemmas for moving and comparing jumps, including the choice of least frequent variables. This checks specific dependencies. It does not establish independence from all upstream lemmas.

[The extractor](majority.py) reads the 120 pinned module bodies needed for `Majority.ParityLeaves` and `Majority.SymmetricFunctions`, including 51 from Note 151. We checked each body against the pinned Git object. We replaced imports with one Mathlib import, scoped each body separately, compiled the combined module and imported it into the audit file. All 19 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. This replay does not test the original module boundaries.

Run `sh replay.sh /path/to/crypto-notes` with Lean 4.34.1 and an absolute `LEAN_PATH` for the project's Mathlib dependencies. After the initial run with cached imports, we ran [the script](replay.sh) with normal imports. The Lean transcript and all three Python logs matched byte for byte.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/reduction.tex#L39-L55
[majority]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/intro.tex#L15-L17
[shrink]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/parity.tex#L15-L18
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Statements/Formulas.lean#L10-L41
[jump]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Definitions/Functions.lean#L25-L54
[substitution]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves.lean#L23-L56
[embed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves.lean#L81-L123
[mid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves.lean#L58-L79
[shrinklean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage.lean#L86-L106
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L35-L103
[result]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L135-L141
[variance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions/Survival.lean#L13-L48
[gain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions/Gain.lean#L21-L35
