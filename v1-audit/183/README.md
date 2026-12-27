# Note 183 — Why the batches depend on the multiplication exponent

**Both main theorems survive.** For the [paper’s schoolbook batches](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/counting.tex#L27-L29), changing the price of an order-$h$ matrix product from $h^3$ to $h^{9/4}$ while keeping the batches makes just one stage cost at least $\Omega(n^{9K/4+3/64})$. One full product costs $n^{9K/4}$. This holds on the full grids even if the square blocks are resized. The paper permits changing the batches too, and that distinction matters.

The [earlier grid review](https://github.com/Deicyde/crypto-notes-audit/blob/bf64a6abb89b645c9b1c7c66e04b19ca53c1b37e/resource-counts/Grid.md#L21-L47) compared upper bounds and counted cross terms. The [baseline review](https://github.com/Deicyde/crypto-notes-audit/blob/bf64a6abb89b645c9b1c7c66e04b19ca53c1b37e/resource-counts/Uniform.md#L3-L18) asked whether one graph program attains a limiting exponent. Here the question is whether **one choice of batches for each input size** can save a power for every fixed price exponent $\tau>2$, even with a different positive saving for each $\tau$. The answer for the displayed dense products is no.

**[New finding #94](Greedy.md).** The displayed first-fit procedure forces at least 60,687 batches that the paper’s coloring excludes at one legal input size. Both constructions meet the property needed by the proof.

## What the price measures

[Lean’s `BlackBox` statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Statements.lean#L23-L42) first fixes $\gamma>0$, then a saving, then $K\ge2$, then the reduction costs for each $n$, and only then ranges over $\tau\ge2+\gamma$. Its [integer-polynomial programs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Definitions.lean#L82-L97) pay

$$
C_\tau=s+\sum_i h_i^\tau
$$

for $s$ scalar operations and square calls of orders $h_i$. A saving of $e>0$ means $C_\tau=O(n^{K\tau-e})$. [Substituting field circuits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Sanity.lean#L168-L190) converts this charge to an upper bound on arithmetic operations. A lower bound on the charge does **not** imply a lower bound on field operations or machine time. The example uses $9/4$ as a price, with no assumption about the true multiplication exponent.

For any fixed family of reductions and fixed $K$, a saving at every $\tau>2$ is equivalent to both $C_2=O(n^{2K+\xi})$ for every $\xi>0$ and $L=\max(\{1\}\cup\{h_i\})=O(n^{K-a})$ for some $a>0$. Indeed $C_2\le C_{2+\xi/K}$ and $L^3\le1+C_3$ give necessity. Conversely $C_{2+\gamma}\le C_2 L^\gamma$, so taking $\xi=a\gamma/2$ gives the saving $a\gamma/2$. This criterion alone leaves open what other reductions can achieve.

## A lower bound for the displayed products

Write $B$ for the number of nonempty batches, $S$ for the kept pairs, $N=n^K$ and $p=n^{K-1}$. The paper uses [one $H$ per batch](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L82-L95) of dimensions $(N,p,p)$ and [one correction product $R$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/algorithm.tex#L108-L116) of dimensions $(r,N,N)$, where $r=|S|n^{K-2}$. The corresponding Lean steps are [the triangle sum](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm/Cost.lean#L98-L104) and [the kept rows](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm/Cost.lean#L126-L140).

Consider ordinary [square blocking with padding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Model/Products.lean#L92-L130). Each call covers a block of one product, and the blocks cover every row, inner-index and column triple of that product. Allow mixed sizes, overlap, padding and scalar products charged as order one. This excludes sharing work between products or exploiting special entries to omit triples. It is an assumption about the implementation, separate from the general `Computes` relation.

For $2\le\tau\le3$ and shortest positive dimension $t$ of a nonempty product, an order-$h$ block covers at most $h^2\min(h,t)\le h^\tau t^{3-\tau}$ triples, by considering $h\le t$ and $h\ge t$. Thus a product of volume $V$ costs at least $Vt^{\tau-3}$. Applying this to $H$ and $R$ with $\tau=2+\gamma$, $0<\gamma\le1$, gives

$$
\frac{C_\tau}{n^{K\tau}} \ge
\max\left\{\frac{B}{n^{1+\gamma}},\ \left(\frac{|S|}{n^2}\right)^\gamma\right\}.
$$

The two unnormalized bounds are $BNp^{\tau-1}$ and $N^2r^{\tau-2}$. The second term is zero when there are no kept pairs. Ignoring all other work only weakens the bound.

## Why changing the block sizes cannot suffice

Let $s_u$ count kept pairs in row $u$. For any dropped pair in that row, the other columns of its batch are all distinct and kept in row $u$ by the [induced matching property](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching.lean#L7-L29). A batch of size $b$ therefore has $b\le1+s_u$ for each row it uses. Give each dropped pair weight $1/(1+s_u)$. Each batch has weight at most one. Convexity of $(n-x)/(1+x)$ yields

$$
B\ \ge\ \sum_u\frac{n-s_u}{1+s_u}\ \ge\ \frac{n(n^2-|S|)}{n+|S|}.
$$

Suppose the same batches save $e_i>0$ at $\tau_i=2+\gamma_i$, with $0<\gamma_i\le1$, for $i=1,2$. The correction at the first price forces $|S|=O(n^{2-e_1/\gamma_1})$. Hence the last display forces $B=\Omega(n^{1+\min(1,e_1/\gamma_1)})$. The batch products at the second price require $B=O(n^{1+\gamma_2-e_2})$. Since $\gamma_2-e_2<1$, it follows that

$$
e_1/\gamma_1+e_2\le\gamma_2.
$$

At a single price this gives $e\le\gamma^2/(1+\gamma)$. Once $e_1>0$ is fixed, any $0<\gamma_2<e_1/\gamma_1$ precludes a saving. This holds for arbitrary induced matchings, even if the blocks change with the price.

## A concrete failure of reuse at $9/4$

For the [paper’s grid and coloring](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L5-L29), take $n=q^m$. Every batch fixes the sum $w=u+v$. Let $c_j$ count the ordered digit pairs with sum $j$. The counts run from $1$ up to $q$ and back down, so

$$
T=\sum_j c_j^2=(2q^3+q)/3.
$$

Erase the first $d=\lceil\kappa m\rceil-1$ coordinates of $u$. Within a batch this map is injective because same-color distinct endpoints differ in at least $\kappa m$ coordinates and $w$ determines $v$ from $u$. Thus a batch with sum $w$ has size at most $\prod_{i>d}c_{w_i}$, indexing from one. Sum that bound once per dropped pair and enlarge the sum to all pairs. This gives

$$
\sum_M |M|^2\le\sum_{u,v}\prod_{i>d} c_{u_i+v_i}=q^{2d}T^{m-d}.
$$

[The kept-pair bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/batches.tex#L24-L39) leaves at least $n^2/2$ dropped pairs eventually. Cauchy–Schwarz now gives, for $\alpha=\log_q(3q^2/(2q^2+1))$,

$$
B\ge\frac{n^4}{4q^{2d}T^{m-d}}
=\Omega(n^{1+\kappa+(1-\kappa)\alpha}).
$$

At $\delta=1/2$ we have $q=256$, $\kappa=1/4$ and $\eta\ln 2=2^{-40}$. The published estimate guarantees that at least half of the pairs drop once $n^\eta\ge4$. We have $\alpha>1/16$ because $(3q^2/(2q^2+1))^2>2$. The $H$ bound at $\gamma=1/4$ gives the claimed excess of at least $3/64$ in the exponent along these grid sizes.

### A legal Lean coloring where the projection fails

[Lean’s coloring and labels](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L109-L124) require squared Euclidean separation. Take $q=256$, $m=5$, $\kappa=1/4$ and color each point by the parity of its coordinate sum. A near neighbor has positive integer squared distance below $5/4$, so differs by a unit step and changes parity. Two colors fit the [allowance of 8,192](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L23-L36). Consider the pairs

$$
((2,0,0,0,0),(0,0,0,28,232)),\qquad
((0,0,0,0,0),(2,0,0,28,232)).
$$

Both have the same sum, color and squared length $54{,}612$. This is within $5/8$ of the mean $54{,}612.5$, so both drop into one batch. Erasing coordinate one merges their first endpoints. Each cross pair has squared length $54{,}608$ and is kept, exactly as [the Lean proof requires](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Grid.lean#L138-L152). This parity example uses only the coloring specification. The [first-fit calculation](Greedy.md) proves that the displayed procedure must also violate the stronger condition, possibly on different pairs.

Taking $d=0$ needs only the fixed sum and gives $B=\Omega(n^{1+\alpha})$ even for [Lean’s restricted grid](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Batching/Computing.lean#L81-L100), as $n\le q^m\le qn$ and the full-grid sum still bounds the restricted sum. This already rules out reuse at $\gamma=1/32$ for $q=256$ in the same blocking model.

## Why the proofs still work

[Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/intro.tex#L23-L33) chooses a lower margin $\gamma$ first. [Its proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/counting.tex#L3-L5) takes $\delta\le\gamma/2$, which pays for both products. Lean [constructs the saving](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Algorithm.lean#L40-L55) and [reuses the program only above that threshold](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Operations.lean#L58-L74). [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/tex/intro.tex#L11-L13) fixes $\omega>2$. With $\varepsilon=\eta(\omega-2)/2$ and $\tau=\omega+\varepsilon/(2K)$, [the intermediate exponent](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L53-L68) is $K\omega-3\varepsilon/2$. This leaves room for logarithmic overhead [before the final bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000183-clique-counting-beats-matrix-product/lean/CliqueCounting/Time.lean#L80-L96). Neither proof needs one batching for arbitrarily small margins.

[Replay](check.py) with Python 3.10+ using `python3 -B check.py | diff -u check.log -`. The [recorded output](check.log) covers all 66,066 dropped sets for $1\le n\le4$, exact minimum batch counts, 32,805 block tests, 36 grid identities, and the parity example. The asymptotic arguments above are mathematical checks. No Lean build was run.
