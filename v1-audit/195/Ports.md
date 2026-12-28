# Note 195 · Do weights, disconnected graphs or large degrees explain the rank gap?

**No.** The two [formal graph conclusions][formal] use different quantifiers. [Corollary 6.2][paper] asks for ordinary graphs modulo two. The other statement allows a new sequence with integer labels for each prime. We checked whether the conclusion depends on this latitude. The following stronger conclusion follows from the note's [Theorem 1.2][main] and [monotonicity lemma][mono].

There is **one pair of sequences** of finite, connected, simple, unweighted bipartite graphs of maximum degree three such that

* the graphs at stage $j$ have equal orders and equal counts of every rooted induced ball through radius $j$,
* the two sequences have a common [local limit][balls],
* in **each** positive characteristic their normalized adjacency ranks tend to two different limits, and
* in characteristic zero every graph has full adjacency rank.

Interleaving the two sequences therefore gives one locally convergent sequence whose normalized rank fails to converge in every positive characteristic. Degree three is the least possible bound. This is a check of the deduction from Theorem 1.2. It supplies no independent verification of that theorem and identifies no error in it.

## Isolate one prime without depending on the other primes

Fix a prime $p$. Take the matrix $M$ of Theorem 1.2 over the prime field, of size $a\times b$ over a free group $H$ of rank $r$. Each of $a,b,r$ is positive since otherwise the two limits coincide. At a normal subgroup of index $D$, let $A$ be the $aD\times bD$ matrix using the note's [right shifts][matrix]. Write $\kappa=\dim\ker A/D$. Use the two residual chains with limits $L\ge1$ and zero.

The indices can be synchronized. Insert $H$ at the start and drop repetitions. Indices are unbounded since the chains are residual in an infinite group. For consecutive terms $N\supset N'$, the normal subgroup $N/N'$ of the finite $p$-group $H/N'$ contains a central subgroup of order $p$. Indeed, under conjugation the nontrivial orbits have sizes divisible by $p$, so the number of fixed points is divisible by $p$ and includes the identity. Take a suitable power of a nonidentity fixed point. Quotient by this central subgroup and repeat. Lifting back inserts terms normal in $H$ at every missing power of $p$. Monotonicity squeezes the inserted nullities between the two old endpoint values after division by index. Both limits are preserved.

Put $h=a+b$. Use a bipartite multigraph with $hD$ vertices on each side and biadjacency matrix

$$
T=\begin{pmatrix}p I_{aD}&W\\0&p I_{bD}\end{pmatrix}.
$$

Lift the coefficients of $M$ to $0,\ldots,p-1$ and include one edge in $W$ for each unit of each shifted term, even when shifts coincide after projection. In $W$ also add $p$ copies of the identity shift at the $h-1$ positions of the first row and first column together, and $p$ copies of each free generator shift at the upper left position. The identity edges connect the top row types to the right column types within each sheet. The diagonal blocks attach the other types, and the generators connect the sheets.

In characteristic $p$, $W=A$ and the diagonal vanishes. Thus $\operatorname{rank} T=(b-\kappa)D$. In every other characteristic $T$ is invertible by substitution. The symmetric adjacency matrix acts by $T$ and its transpose on separate inputs, so its nullity is $2(a+\kappa)D$ in characteristic $p$ and zero otherwise. Passing to any extension field does not change rank, by the minor criterion.

## Replace each vertex by a path

Give each vertex type an order on its incident edge occurrences before taking any quotient. At both ends of one fixed copy of the first diagonal edge put that occurrence first. A degree $e$ vertex becomes a path on $4e-3$ vertices. Number them starting at one. Attach the $e$ old edges to distinct positions $1,5,9,\ldots,4e-3$ in the chosen order. All attachments have the same color on a path. The result is connected, simple and bipartite, and has maximum degree three. Even parallel edges now have different endpoints. The first and last attachment positions have degree two since $e\ge p$.

Here is why this preserves nullity, including in odd characteristic. Write $d=e-1$, let $b_i$ be the value across the external edge at position $4i+1$, and set fictitious boundary values $z_0=z_{4d+2}=0$. The kernel equations on the path give

$$
z_{k+2}=-z_k-\begin{cases}b_{k/4}&4\mid k,\\0&\text{otherwise}\end{cases}
\qquad(0\le k\le4d).
$$

Starting with $z_1=x$, induction gives $z_{4i+1}=x$ and $z_{4i+2}=-\sum_{t=0}^i b_t$. The right boundary therefore imposes exactly the old vertex equation. All attachment values on a given path agree, and each old kernel vector has a unique linear extension by the recurrence. Restriction and extension are inverse linear maps.

If $m_p$ is the sum of the lifted coefficients, the edge count per sheet before replacement is $E_p=m_p+p(2h+r-1)$. Summing $4e-3$ gives $C_p=8E_p-6h$ vertices per sheet. In characteristic $p$ the new normalized rank is

$$
1-\frac{2(a+\kappa)}{C_p}.
$$

For example, in the note's [64-element grid][grid] take the [six binary coordinates][scale] used in our [earlier check](Radius.md). Each entry has at most one supported shift before evaluation, so the [one-sheet count](graph.log) gives $m_2=2{,}415{,}616$ without cancellation. Here $a=24{,}576$, $b=13{,}056$, $r=3969$ and $C_2=20{,}366{,}848$. The one-sheet nullity after replacement is $2(37{,}632-11{,}322)=52{,}620$. The [explicit chains][chains] give a limiting difference of at least $12/C_2$ before mixing, since restriction of scalars multiplies nullity by six.

## Match the rooted balls and join the components

For each prime this is one fixed template of $C_p$ vertex types with a finite set of possible shifts. For fixed radius $R$, each type's ball in either tower eventually agrees with its ball on the infinite group. Equality of endpoints of walks of length at most $R+1$ tests only finitely many group differences, and all nonidentity differences are eventually excluded by residuality. The extra step tests edges between boundary vertices, as required for induced balls. Left translation preserves the right shifts, so each type occurs equally often on all sheets. The comparison also preserves the ordered ends of the chosen first diagonal edge over the identity sheet.

List the primes $p_i$ starting at $i=1$. At stage $j\ge1$ take both components for each $i\le j$ at a common index $D_i$ in their refined chains, with exponent at least $j$, order $n_i=C_{p_i}D_i\ge j$, and all type comparisons valid through radius $2j+2$. These indices can vary with $j$. Set

$$
\alpha_{j,i}=\frac{2^{-i}}{1-2^{-j}},\qquad
t_i=\frac{\alpha_{j,i} B}{n_i+4}.
$$

Choose a positive integer $B$ clearing denominators so that all $t_i$ are positive integers. Take $t_i$ copies of the corresponding component on each side in the same order.

Join consecutive copies by a path of three edges from the left endpoint of the reserved edge in one copy to the right endpoint in the next. Add a private leaf to each of the two new internal vertices. This uses four new vertices per join and gives two connected bipartite graphs of order $B-4$ with maximum degree three. Each leaf equation forces the neighboring internal value to vanish. The internal equations then determine the leaf values uniquely from the old endpoints. Thus the component nullities add exactly in every field.

For exact matching, pair the neighborhoods of each reserved edge using the type comparison above. In each component, all roots within distance $j$ of either attachment and their old radius-$j$ balls fit in the matched region, since the attachments are adjacent. The same matched regions and identical joins determine the new balls of those roots and of all new vertices. All remaining old roots see unchanged balls. We have removed equal multisets of old balls and added equal multisets of new ones.

For convergence at fixed radius $R$, the joins affect at most $O_R(\sum_i t_i)$ roots by the degree bound. This fraction tends to zero since $n_i\ge j$. For each fixed $i$ the original frequencies stabilize and $t_i n_i/(B-4)\to2^{-i}$. Truncating the geometric tail gives convergence of each frequency to the same limit on both sides. In characteristic $p_i$, only the $i$th components contribute nullity. The two normalized rank limits are therefore

$$
1-2^{-i}\frac{2(a_i+L_i)}{C_{p_i}}
\quad\text{and}\quad
1-2^{-i}\frac{2a_i}{C_{p_i}}.
$$

Finally, every finite simple graph of maximum degree two is a union of paths and cycles. On each component two successive values determine an adjacency kernel vector by the recurrence, with an isolated vertex needing only one. Components of order greater than $s$ contribute at most $2/s$ to normalized nullity. The contribution from smaller components, including order $s$, is determined by radius-$s$ balls. Letting $s$ grow proves locality in degree two.

## Evidence and limits

[Ports.lean](Ports.lean) proves the recurrence, the endpoint test, unique extension across matched attachment positions, and the block kernel dichotomy over a field. The [nine axiom reports](Ports.log) use only standard Lean axioms. The graph interpretation, counting, chain refinement and limiting arguments above are written proofs.

[The finite check](subcubic.py) constructs both graphs for a separate small example with $M=1-X$ on ten cyclic sheets, $X$ acting by step one or two and a second generator by step three. It joins one component for each of $2,3,5$ and eliminates the full adjacency matrices. [Both graphs](subcubic.log) have 4,448 vertices. Every paired root has isomorphic induced balls through radius eight. The ranks are 4,426 and 4,424 in **each** of characteristics two, three and five, and 4,448 in characteristic seven. The script also checks 392 path and cycle cases. These finite examples test the construction only. The asymptotic gap uses Theorem 1.2.

To replay, run Lean 4.34.1 with the note's Mathlib environment on Ports.lean and run Python 3.10 or later on subcubic.py with assertions enabled.

[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L51-L61
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/consequences.tex#L13-L23
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L22-L32
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L74-L79
[balls]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Graphs.lean#L16-L47
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L21-L42
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L132-L136
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Scalars.lean#L67-L84
[chains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L114-L126
