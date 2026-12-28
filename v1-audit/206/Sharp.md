# Note 206 · How often can the best decoder be wrong?

**Even with the entire received word, the best guaranteed chance of a correct answer can be just one in $2.69\times10^{38}$ for three queries at the threshold of Theorem 1.2.** This is a rounded denominator. A single change to the encoding matrix can then destroy every positive guarantee while preserving all maximum matching **sizes**. Neither fact breaks the length theorem. We checked the two places the proof might have needed more, namely the [matching reduction][match] and the [choice of a large projection scale][scale].

## The exact guarantee

Let $r=\lfloor\rho n\rfloor$ and $B=\binom{r+q}{q}$. Under [Definition 1.1][paper], there is always a decoder with success at least $1/B$ for every message, requested symbol and allowed corruption. It suffices to choose positions before seeing any answers and take a linear combination of their entries. The original decoder can be adaptive and nonlinear. This improves the $2^{-n}$ existence guarantee from taking [a uniform random subset][equiv]. It concerns the best decoder available for a code.

Here is a proof. Fix the symbol $j$. By the [erasure characterization][equiv], every set of at most $r$ erasures misses some set of at most $q$ rows spanning the coordinate functional $e_j$. Retain an inclusion-minimal family of these decoding sets with that property. For each remaining $S_i$, deleting it would leave some $Z_i$ of size at most $r$ hitting every other remaining set. Necessarily $Z_i$ misses $S_i$.

Apply the permutation argument for the Bollobás set pairs inequality. In a uniform random ordering of the positions let event $i$ mean that all of $S_i$ precedes all of $Z_i$. Events $i$ and $j$ for different indices are disjoint. A point in $S_i\cap Z_j$ and one in $S_j\cap Z_i$ would have to precede each other. Each event has probability

$$
\binom{|S_i|+|Z_i|}{|S_i|}^{-1}\ge 1/B.
$$

There are at most $B$ sets. Use the uniform distribution on them for the requested symbol. At least one choice avoids all errors. The [earlier check](README.md) concerns the uniformity needed in the forward implication. The same conclusion applies after the [transfer for partial procedures](Transfer.md).

## A single word attains the bound

Take $q\ge2$, integer $s\ge15q$, $k=q+s$, $\rho=1/4$. Let $c\in\{1,2,3\}$ be congruent to $2^s+q$ modulo three. Put

$$
r=(2^s+q-c)/3,\qquad m=r+q,\qquad n=m+2^s-c=4r.
$$

Then $\rho k\ge4q$, with equality at $s=15q$. Use either field in the [actual theorem][statement].

* Regard the first $q$ message symbols as the coefficients of $f$ of degree less than $q$. Store its values at $a_i=\lambda p_i$ for $1\le i\le m$, where the $p_i$ are the first $m$ primes in increasing order and $\lambda>0$. Any $q$ evaluations recover every coefficient. Any smaller set recovers none. Extend it to $q-1$ nodes and take the monic polynomial with those roots. It vanishes there and every coefficient is nonzero since the roots are positive.
* For the last $s$ symbols store all subset sums except $c$ of them, omitting the empty sum among those $c$. For each symbol, pairing subsets that differ just in that symbol gives at least $2^{s-1}-c>r$ disjoint pairs whose differences recover it. At most $r$ erasures always leave a pair and at least $q$ evaluations intact.

Now receive the same word every time, with $a_i^q$ in the first block and zeros elsewhere. For **each** $q$-subset $S$ of the first block take the message with tail zero and

$$
f_S(X)=X^q-\prod_{i\in S}(X-a_i).
$$

The leading terms cancel and this word differs from the encoding at exactly $r$ positions. The requested constant terms are $(-1)^{q+1}\lambda^q\prod_{i\in S}p_i$, all distinct by unique factorization. Even a decoder reading every position must give these $B$ answers on disjoint events of its random choices. Lean's [measurable witnesses][definition] suffice. If each has probability at least $\varepsilon$, then $B\varepsilon\le1$. At $q=3,s=45$ this gives $k=48$, $n=46,912,496,118,444$ and $B=268865080036457531260104614768410869964$.

Sharpness also holds at **every sufficiently large integer radius** for fixed $q$. Use $\rho=1/8$, $n=8r$, $s=\lfloor\log_2 r\rfloor+2$, $k=q+s$ and the same first block. For $r\ge2^{31q-2}$, $k\ge32q$. The remaining $7r-q$ slots fit all $2^s\le4r$ subset sums. Fill spare slots with copies of one tail symbol. Each tail symbol has $2^{s-1}>r$ disjoint pairs. The same word and messages still work.

## One changed entry, one failing erasure

Return to the first family. Set $T=a_m$, let $K$ consist of the last $q$ evaluation positions and put $d=\prod_{i\in K\setminus\{m\}}(T-a_i)$. In the final evaluation row replace $T^{q-1}$ by $T^{q-1}-d$. This changes one entry by an arbitrarily small absolute amount as $\lambda$ decreases. Both encoders remain injective.

For $q$ rows containing the changed one, the only possible nonzero polynomial in the kernel, up to scale, has the other $q-1$ nodes as roots. The changed row kills it precisely when their product of gaps from $T$ is $d$. This product has a unique minimum at the nearest $q-1$ nodes. Thus only $K$ fails and its kernel polynomial has every coefficient nonzero.

Nor can a shorter set now recover a coefficient. Extend one containing the changed row to that row and $q-2$ ordinary nodes. Write $P$ for the monic product of their linear factors. The polynomial

$$
(X-u)P(X),\qquad u=T-d/P(T)
$$

vanishes on all the selected rows under the modified map. The product $P(T)$ is at least the product of the smallest $q-2$ gaps, so $d/P(T)\le T-a_{m-q+1}<T$. Every root is positive, even for $q=2$ with $P=1$. Tail rows cannot help with the first block by projection onto its coordinates.

Consequently the only failing erasure of size at most $r$ is the complement of $K$ **within the first block**. If any extra evaluation survives, exchange it for a member of $K$ to obtain a good set. On the failing erasure, even the all-zero received word lies within radius $r$ of encodings of every scalar multiple of the kernel polynomial with zero tail. Their distinct constant terms rule out any common positive success probability.

## What survives the two proof steps?

**Matching size.** Each first-block symbol needs $q$ evaluation rows. The maximum number of disjoint decoding sets before and after the change is $\lfloor m/q\rfloor=\lfloor r/q\rfloor+1$. Partition as many rows as possible into groups of $q$. If $K$ occurs, exchange a row with another group, possible because $r\ge q$. The exact same groups work for both codes. Tail maxima also agree because projecting any decoding set onto the tail preserves decoding there. For the original code this first-block count is the smallest possible, since the union of a maximal matching must have more than $r$ positions.

Both matrices therefore meet the conclusion of [Lemma 4.3][lemma] at $\gamma=\rho/q$. Recovering the original decoding guarantee from those numbers would be false. The [converse][reverse] requires $\gamma>\rho$, and the [length proof][length] only uses the forward implication and [Proposition 4.4][use].

**Projection scale.** Can bad conditioning invalidate the proof even for the original good code? In the [actual hypergraph][graph] take the target $e$ for the highest coefficient. Every matching for that target uses edges of $q$ evaluation rows. Let $G$ be the sum of the $q$ orthogonal projections onto their lines. Each row starts with one, so $e^*Ge\le qT^{2q-2}$. By Cauchy–Schwarz,

$$
e^*(I+RG)^{-1}e\ge\frac1{1+R e^*Ge}\ge\frac1{1+RqT^{2q-2}}.
$$

The [paper's half bound][scale] forces $R\ge 1/(qT^{2q-2})$. For [Lean's construction][targets] with matrices equal to $R$ times the projections, the bound must hold for every positive definite $M\ge RG$. Taking $M=\delta I+RG$ and sending $\delta$ down to zero doubles the necessary lower bound on $R$. This calculation concerns the particular projection witnesses. The exported existential permits other matrices.

This obstruction occurs at fixed dimensions as $\lambda$ decreases. To reach [the branch that uses these matrices][branch] choose $s$ so large that $\Delta=k/(4q)\ge(10q)^4$. At equality in the length theorem's size premise, the simpler branch already suffices.

For a fixed code write each edge target as a sum of vectors $u_i$ in those row lines. Choose a finite $C>0$ bounding $\sum_i\|u_i\|^2$ on every edge, including the tail edges and padding with zeros if necessary. Cauchy–Schwarz gives $|e^*x|^2\le Cx^*Gx$. For $M\ge2CG$ positive definite, take $x=M^{-1}e$ to obtain $(e^*x)^2\le(e^*x)/2$. This supplies the required scale separately for each code. The [remaining bound][later] uses rank and the half bound, so the unbounded scale never becomes a hidden dependence in the theorem's constant.

For the [matching vector application](Lines.md) we also computed the best possible success on a family of the actual character codes. Its error limit is strict, and the corollary avoids using a decoder there.

## Reproduction and limits

Run **python3 -B sharp.py** and compare [the output](exact.log). The [script](sharp.py) checks all small supports and erasures in three reduced evaluation blocks with rational arithmetic, solves the matrix systems on every edge there, tests small tail matchings and checks the parameter formulas at large sizes. It does not construct exponentially long arrays.

[Support.lean](Support.lean) checks disjointness of the permutation events, the exchange argument and arithmetic margins given $2^s\ge2q+18$. From this directory run the following command and compare [the axiom report](Support.log).

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Support.lean

The full mathematical argument above is by hand. These checks do not rebuild the upstream analytic proof.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/intro.tex#L10-L22
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Statements.lean#L13-L23
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Definitions.lean#L19-L50
[equiv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L149-L174
[match]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/codes.tex#L28-L40
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L129-L145
[reverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L176-L191
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L134-L164
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L96-L129
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L21-L39
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/proof.tex#L5-L15
[targets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Hypergraph/Targets.lean#L37-L67
[branch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Hypergraph.lean#L97-L112
[later]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Hypergraph.lean#L20-L61
