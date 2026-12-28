# Note 157 · Can the oracle search the wrong sequence?

**Nearly every decomposable counter lacks a proof.** For either construction, at all sufficiently large sizes and with valid advice, at most a fraction $2^{-ns\log_2(n)/10}$ of decomposable binary matrices have proofs in the formal chain. The largest counter is decomposable but unprovable. So searching for a largest decomposable matrix would fail. The [actual oracle search][search] uses a different predicate and survives this challenge.

The [paper][paper] runs out of short proofs. [Lean][step] instead requires the current matrix to be [decomposable][D] and its counter to be zero or have a provable predecessor. More precisely, these are necessary conditions for a proof, by [soundness for the chosen description][sound]. Thus if $F$ is the first counter with no decomposition, every provable counter is strictly below $F$. We do not infer that every counter below $F$ has a proof. The argument needs only this upper bound.

## Actual parameters

Let $n=2^\nu$ be the order **inside the chain**, $q$ the fixed field size there, $r$ the rank cap and $s$ the number of permitted changes in each row and column. The [linear-rank case][linear] uses $r=\lfloor n/c\rfloor$ for a fixed $c\ge4q$ and $s=2^{\lfloor\nu/33\rfloor}$. The [valid advice argument][valid] for this case is used at multiples of 33. The [other case][almost] uses [these exponents][exponents], eventually $r=n/2^{4(\lfloor\sqrt\nu\rfloor+1)}$ and $s=2^{\lfloor\log_2(r)/2\rfloor}$. In both cases $r\le n/8$, $s\le\sqrt n$, $s/\log n\to\infty$ and $rs/n\to\infty$.

## Where the first failure occurs

[Rows][rows] occupy contiguous intervals with the [lowest bit first][bits]. The first $2^{nm}$ counters have arbitrary first $m$ rows and zeros elsewhere. Put

$$
U=r+\left\lceil\frac{n+2rs\lceil\log_2(nq)\rceil+1}{n-r}\right\rceil .
$$

Eventually $U\le 2r$. In the top $U$ rows there are at most $(nq)^{Us}$ sparse parts, listing positions and values with zero padding. Fix one. In the difference matrix, choose $r$ columns spanning the rest, extending a basis if necessary. The choice of columns and their original bits costs at most $n+Ur$ bits. Each remaining column has at most $2^r$ options since projection on at most $r$ coordinates is injective on the column space, and each projected coordinate is a translated bit. Thus the base-two logarithm of the count is at most

$$
Us\lceil\log_2(nq)\rceil+n+Ur+r(n-r)<Un .
$$

So $F<2^{nU}$. This tightens the [whole-square count][count] to a statement about the search order.

For the other direction let $B=q^d$ be the least such power at least $4n/s$, $G=\lfloor r/B\rfloor$, and $L=r+(G-1)d$. Every matrix supported in the first $L$ rows has a decomposition. Split off $G$ blocks of $B$ rows. Let $H$ be the $d$-row matrix listing all field vectors of length $d$ as columns. For each matrix column choose an independent uniform target $y$ of length $d$. In each block change the entry indexed by $y-Hx$ by adding one to the block column $x$ there, skipping zero differences. All corrected blocks have identical images under $H$.

Each column changes at most $G\le s$ times. A row is used with probability at most $1/B$ per column. By a union bound over sets of $s$ columns, its probability of reaching $s$ is at most $(\mathrm e n/(Bs))^s\le(\mathrm e/4)^s$. The sum over rows tends to zero. Some choice works everywhere. Equality of the block images imposes $(G-1)d$ independent linear constraints since $H$ has full row rank. This leaves rank at most $r$. Thus $2^{nL}\le F$, and together the bounds give

$$
\log_2 F=nr+\Theta(rs\log n).
$$

## How many decomposable counters are skipped?

Choose the first $r$ rows arbitrarily. Inside the remaining rows and first $sK$ columns place an $s$ by $s$ array of independent permutation matrices of order $K=\lfloor(n-r)/s\rfloor$. Fill unused positions with zero. These blocks make a legal sparse part. Hence there are at least $2^{nr}(K!)^{s^2}$ decomposable counters. From $K!\ge(K/\mathrm e)^K$ their log count exceeds $nr+(7/16-o(1))ns\log_2 n$. In contrast, $nU\le nr+(2/7+o(1))ns\log_2 n$. The difference proves the claimed fraction. The all-ones last counter has rank one and lies beyond $F$.

The [induction][search] uses the initial segment of provable counters, handles the empty case at zero, and attempts the successor of a greatest proof-bearing counter. It never assumes that compressibility persists backwards. This supports both [main claims][main].

[Python](prefix.py) exhausts binary decompositions at orders three and four with $s=1$. At order four with rank cap one, 17,726 of 17,786 decomposable counters lie after the first failure. It also tests the block construction and 18 sets of large parameters, using illustrative $c=4q$. Run **python3 -B prefix.py** and compare with [the log](prefix.log). These tests neither extract the verifier nor decide which counters have proofs. The asymptotic argument is by hand.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/tex/framework.tex#L108-L120
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Chain.lean#L69-L76
[D]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Decomposition/Sparse.lean#L18-L28
[sound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Chain.lean#L141-L160
[linear]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Halving.lean#L102-L120
[almost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/AlmostLinear.lean#L94-L106
[exponents]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/AlmostLinear/Descriptions.lean#L19-L28
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Chain.lean#L44-L52
[bits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Chain/Counter.lean#L3-L18
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Decomposition/Counting.lean#L42-L60
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Chain/Induction.lean#L18-L57
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Statements.lean#L14-L39

[valid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Halving.lean#L113-L120
