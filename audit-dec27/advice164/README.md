# Note 164 · How much does “any basis” change the advice cost?

**Theorem 1.2 survives.** Its read lower bound covers every ordered binary basis at each length. The polynomial-time result chooses one sequence of power bases. Requiring a uniform algorithm to work with *arbitrary* choices of the bases changes the problem substantially.

Take five uniform independent $N$-bit blocks. Advice means one binary string per length, independent of the input and coins. The cost below concerns a fixed polynomial-time Turing machine that learns the choice only through that string.

| Which bases can the sequence use? | Advice for success at least $2/3$ on uniform inputs |
|---|---|
| The actual witness for `ProdInP` | None, even for exact computation |
| Arbitrary power bases | $N-\log_2N+O(1)$ by the [previous proof](../../v1-audit/164/Advice.md) |
| Arbitrary ordered binary bases | $N^2-\log_2N+O(1)$ by the argument below |

The last two rows give a worst-case cost over sequences. For each row a single deterministic polynomial-time machine with that much advice can answer correctly on every input. In the last row one computable sequence of bases forces the lower bound for each fair-coin machine with worst-case polynomial time at every sufficiently large $N$ for that machine. Here computable means that basis matrices can be generated in one fixed effective presentation of the field at each degree. Transporting them along a field isomorphism leaves every answer unchanged. The additive loss may depend on the machine. The same sequence forces $N^2-O_{\mathrm{machine},\delta}(N)$ bits for any fixed advantage $\delta>0$, with the cutoff allowed to depend on the machine and $\delta$. The weaker estimate matters at small advantages. At $\delta=1/64$ every sequence admits an algorithm with $N^2-N+1$ bits.

## What the source requires

* [Definition 1.1 and Theorem 1.2][paper] and the [Lean statements][statements] agree. Fix $n=5N$, $S\ge1$, $n/S\ge 2^{1000}$. In **any** [ordered basis][basis], time at most $n\log_2(n/S)/1000$ and width at most $2^S$ give success at most $1/2+\exp(-(n/S)^{1/3})$. The [randomized definition][program] bounds resources on every supported program. The [proof][lower] averages the deterministic bound over independent program choices. Even a program selected specifically for the basis must obey this bound. The graph itself need not be produced uniformly.
* In [`ProdInP`][statements], a single sequence of power bases is chosen **before** the polynomial-time evaluator. [`findIrreducible`][shoup] supplies polynomial coefficients uniformly from unary degree. [`exists_polynomialBasis`][inP] chooses a root and proves the product answer is the constant coefficient of the polynomial remainder. That expression is independent of which root was chosen. The disjoint-union input tag is $N-1$ for block length $N$, so unary encoding adds only linear length.
* [`prodLanguage`][language] uses the same sequence for membership and hardness. With input length $m\ge5$ it uses $N=\lfloor m/5\rfloor$ and ignores at most four bits. [`prodLanguage_hard`][hard] proves a worst-case bounded-error statement for any sequence by giving the program a full string with possible repeated suffix bits, then unrolling the first $T$ steps. There is no need for that embedding to preserve a uniform distribution. The final implication uses exactly the sequence witnessing `ProdInP`. See [the previous average-case check](../model164/README.md) for a different embedding.
* In [Advice.md](../../v1-audit/164/Advice.md), the collision count is for ordinary polynomial products before reduction. Two distinct degree-$N$ moduli preserve it because the product has degree below $2N$. The last nonzero block makes the two-field bilinear pairing nondegenerate. The power-basis indexing argument also works at even $N$. Its cyclic-vector construction uses full factor multiplicities, and the automaton counts closed walks with a distinguished starting time before division by the period. I reran [basis.py](../../v1-audit/164/basis.py) and obtained its recorded output. For $N=1$ two choices of linear polynomial give the same one-element basis, immaterial to the asymptotic counts.

These comparisons concern the numbered read lower bound and its witness in P. They make no identification between polynomial-time advice, the branching program's width, and the separate machine model in [finding 40](../../resource-counts/Reads.md).

## Counting functions, including their correlations

Let $F$ have $Q=2^N$ elements. Write two ordered bases as binary linear isomorphisms $T,U$ from bit vectors to $F$. Put $A=UT^{-1}$. Write $L$ and $K$ for the first-coordinate functionals in these bases, so $KA=L$. Writing each original bit block as $x_j$ via $T$, the two signs are

$$
(-1)^{L(\prod_j x_j)},\qquad
(-1)^{K(\prod_j A x_j)}.
$$

Let $\rho$ be the expected product of the signs. We show that for $N\ge145$ two distinct functions satisfy

$$
0\le\rho\le 1/32+2^{98-N}<1/18.
$$

### Large correlation forces a map close to a field symmetry

Write $M_s$ for multiplication by $s$ in $F$. The pairings $L(uv)$ and $K(uv)$ are nondegenerate since multiplying by any nonzero element is onto. Let $A^*$ satisfy $L(u A^*v)=K((Au)v)$. It is invertible. Fix the first three blocks and put $s=x_1x_2x_3$, $t=(Ax_1)(Ax_2)(Ax_3)$. Averaging over the last two blocks gives exactly

$$
2^{-\operatorname{rank}(M_s-A^*M_t A)}.
$$

Indeed averaging a linear sign over the last block gives one or zero according as the preceding block is in that kernel or outside it. This also proves nonnegativity.

Suppose that for some fixed nonzero $x_2,x_3$ there are more than $\sqrt Q$ nonzero choices of $x_1$ with this rank at most $h$, and that $N>24h$. Choose one such pair $(s_0,t_0)$. Taking the inverse of the reference matrix times each corresponding matrix on both sides gives

$$
D(s/s_0,t/t_0)\le2h,\qquad D(a,b)=\operatorname{rank}(A M_a-M_b A).
$$

Inverting two invertible matrices preserves the rank of their difference, multiplying by invertible matrices preserves rank, and the triangle inequality adds the two errors. Hence $D(a,g(a))\le2h$ on a set $S$ of more than $\sqrt Q$ distinct $a$.

The cost $D$ is subadditive under coordinatewise addition and multiplication of pairs. For multiplication insert the intermediate term $M_b A M_c$ between $A M_a M_c$ and $M_b M_d A$. Simultaneous inversion of nonzero entries preserves cost. Two pairs sharing one coordinate and differing in the other have total cost at least $N$, since their difference has full rank.

For every $z\in F$, the map $(a,b)\mapsto a+zb$ on $S^2$ has a collision. Thus $z=(a+c)/(b+e)$ with $a,b,c,e\in S$ and $b\ne e$. The images $g(b),g(e)$ differ by the full-rank observation. Applying the same formula to the images gives $\sigma(z)$ with $D(z,\sigma(z))\le8h$. This is unique. Adding or multiplying two such pairs gives cost at most $16h$, which together with $8h$ is still below $N$. Hence $\sigma$ preserves both operations. It fixes zero and one, is injective and therefore is a field automorphism.

Set $B=\sigma^{-1}A$. For every $a\ne0$ there are at least $2^{N-8h}-1$ nonzero $v$ with $B(av)=aB(v)$. Average over nonzero $a,v$ in the other order. For some $v$ the same lower bound holds on the number of $a$. Put $c=B(v)/v$, nonzero. As $av$ ranges over the nonzero field elements, $B$ agrees with multiplication by $c$ at those points and at zero. Its difference from that multiplication has rank at most $8h$. Consequently

$$
A=\lambda\sigma(I+E),\qquad \lambda\ne0,\qquad d=\operatorname{rank}E\le8h.
$$

Here $\lambda=\sigma(c)$ and $E=M_{c^{-1}}B-I$.

### The five blocks give the factor $1/32$

If $\rho\ge1/32$, take $h=6$. Triples with rank above six contribute at most $1/128$ and triples containing zero at most $3/Q$. Thus more than a $1/64$ fraction of triples are nonzero with rank at most six. Fixing two blocks by averaging gives the required set of size greater than $\sqrt Q$ when $N\ge145$. Hence $d\le48$.

Write $K(\lambda^5\sigma(z))=L(wz)$ for a unique $w\ne0$, by nondegeneracy. Condition on $b_j=E x_j$ for all five blocks. Each $x_j$ is independently uniform on a coset of $V=\ker E$. If $w=1$ and every $b_j=0$, the two signs agree. Otherwise the conditional correlation in absolute value is at most $4\cdot 2^{2d}/Q$.

To see this, average over block $j$ first. It gives zero unless

$$
\prod_{k\ne j} x_k+w\prod_{k\ne j}(x_k+b_k)
\ \in\ V^\perp=\{u:L(uv)=0\text{ for every }v\in V\}.
$$

This set has $2^d$ elements. If $w\ne1$ the polynomial has nonzero degree-four term. Otherwise choose $j$ different from some $i$ with $b_i\ne0$. The degree-three monomial omitting $i,j$ then has nonzero coefficient. For each prescribed value the probability is at most $4/(Q/2^d)$ by the polynomial root bound on a product of sets of that size. This bound follows by induction, separating the leading coefficient in the last variable and using the univariate bound when that coefficient is nonzero. A union bound proves

$$
\left|\rho-\mathbf 1_{w=1}\,2^{-5d}\right|\le4\cdot2^{2d}/Q.
$$

If $d=0$ and $w=1$, the functions coincide. All remaining cases give the claimed correlation bound. The constant is asymptotically attained. Set $A x=x+L(x)b$ for nonzero $b\in\ker L$. This is an involution preserving $L$, with $d=1$, $\lambda=1$, $\sigma=I$, $w=1$. Its correlation differs from $1/32$ by at most $16/Q$.

### How many choices give the same answer?

Equality of functions gives $\rho=1$, hence $d=0,w=1$ in the preceding argument. Now $KA=L$ implies $K(\lambda^5\sigma(z))=K(\lambda\sigma(z))$ for every $z$. As $K$ is nonzero, $\lambda^4=1$, so $\lambda=1$ in characteristic two. Conversely every field automorphism preserves the answer. There are $N$ such automorphisms. The $N$ Frobenius powers are distinct by the polynomial root bound, and an automorphism is determined by the image of a degree-$N$ generator, which has at most $N$ conjugates. For $N\ge145$ the number of distinct answer functions is therefore

$$
M=\frac{|\mathrm{GL}_N(2)|}{N}
=\frac{2^{N^2}}{N}\prod_{j=1}^N(1-2^{-j}).
$$

The product lies between $1/4$ and $1$, since the factors after the first have product at least one minus the sum of the omitted fractions.

## One computable sequence against all predictors

Fix a machine and advice string. Its expected output sign is a vector of norm at most one under the uniform inner product. Success at least $1/2+1/(2i)$ means correlation at least $1/i$. At most $2i^2$ targets meeting this threshold can have pair correlations at most $1/(2i^2)$ among themselves. Indeed the squared norm of their sum, for $m$ targets, is at least $m^2/i^2$ by Cauchy–Schwarz and at most $m+m^2/(2i^2)$ by expansion. This is the [previous packing lemma](../../v1-audit/164/Pack.lean). For $i\le3$ the pair bound above applies to every two distinct targets. In particular one predictor succeeds at rate $2/3$ on at most 18 targets.

For $i>3$ set $h_i=\lceil\log_2(8i^2)\rceil$. Assume $N>24h_i$. Correlation at least $1/(2i^2)$ leaves a fraction at least $1/(2i^2)-2^{-h_i-1}-3/Q>1/(4i^2)$ of nonzero triples with rank at most $h_i$. Thus $Q/(4i^2)>\sqrt Q$, and the first part of the proof puts every such neighbor of a fixed target among at most

$$
N(Q-1)\,2^{16h_iN}
$$

ordered bases. Count the automorphism, the nonzero scalar, and a rank-at-most-$8h_i$ matrix via its factorization through $8h_i$ binary coordinates. Divide by $N$ for equivalent bases since every representative of a neighbor qualifies. A maximal subset of successful targets with pair correlations at most $1/(2i^2)$ has at most $2i^2$ members and their neighborhoods cover all successful targets. Thus at most $2i^2 2^{H_i}$ functions work, with $H_i=(16h_i+1)N$ for $i>3$ and $H_i=0$ for $i\le3$.

Enumerate pairs of fair-coin machines and positive integers $i$, indexed by $k\ge1$. At each $N\ge145$ consider the first $N$ pairs, skipping any unmet size condition. Simulate up to $N^N$ steps with a fixed answer on timeout. For pair $k$ exclude every function reaching the threshold for any string of length at most

$$
\lfloor\log_2 M\rfloor-H_i-6-2\lceil\log_2 i\rceil-2\lceil\log_2 k\rceil .
$$

A negative cap allows no strings. Summing over lengths gives excluded fraction at most $1/(16k^2)$, so some function always remains. Choose the first remaining basis in a fixed effective enumeration and use any basis at small sizes. This calculation is finite by enumerating the inputs and bounded coin tapes. No efficient selection is claimed. For each fixed machine and $i$ the cutoff eventually covers polynomial time on all these strings. Taking $i=3$ or any fixed $i$ with $1/(2i)\le\delta$ gives the advertised bounds.

## Matching descriptions

Use the [uniform reference field][shoup]. In a normal basis squaring rotates the coordinates. The [previous construction](../../v1-audit/164/Advice.md) computes such a basis in polynomial time. The rows of the matrix for $T$ in those coordinates are distinct $N$-bit words. Cyclically rotating them composes with a Frobenius power and preserves the answer. Put the least row first. Describe the unordered set of rows and then the permutation of the other $N-1$. There are at most $\binom{Q}{N}(N-1)!\le 2^{N^2}/N$ descriptions. To decode, split the index by $(N-1)!$. For sorted rows $0\le r_1<\cdots<r_N<Q$ use subset index $\sum_j\binom{r_j}{j}$. The largest row separates consecutive index ranges by Pascal's identity, so successive binary searches recover all rows. Factorial digits recover the permutation. The integers have polynomial bit length. Apply $T$, multiply in the reference field and read the first coordinate (index zero) via $T^{-1}$, returning an arbitrary default on invalid advice.

For the smaller advantage, send $N-1$ columns of $T$, omitting the last. They determine the first-coordinate functional on their span. One extra bit gives its value at a canonical vector completing them to a basis. If all five blocks have zero in that last position, compute the answer exactly. Otherwise guess a fair bit. The favorable event has probability $1/32$, giving advantage $1/64$.

## Replay and limits

Run `sh replay.sh /path/to/crypto-notes` at the [source pin][paper] with Elan, Lean 4.34.1 and Python 3.10+. [The runner](replay.sh) checks 14 strict [axiom reports](expected.log) and [the finite log](expected-python.log). [Transport.lean](Transport.lean) proves the pair collision, ratio extension and common automorphism conclusion **assuming** the displayed rank laws and elementary scalar identities. [Average.lean](Average.lean) proves the double-counting and common scalar step given the row counts and permutation identities. These are standalone Std proofs. The matrix rank laws, conditional correlation, advice bounds, algorithms and comparison to upstream are written arguments. This replay does not rebuild Mathlib or import the upstream project.

[check.py](check.py) exhausts the ordered bases in dimensions 2–4, checking function classes using all symmetric multilinear coefficients, index round trips and one-bit functional extension. It compares every pair of truth tables in dimensions 2–3 and checks the rank-one family through dimension 7, including direct five-block comparisons through dimension 4. The small cases do not establish the asymptotic bounds.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L9-L33
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L18-L60
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L22-L60
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L64-L81
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/LowerBound.lean#L14-L51
[shoup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Shoup.lean#L85-L91
[inP]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/InP.lean#L17-L42
[language]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Language.lean#L58-L86
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Language.lean#L88-L125
