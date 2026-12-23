# Note 177 · Stronger bounds under both weighting rules

The [published family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/formula.tex#L4-L17) admits a stronger numerical lower bound. A second result changes the game by giving the final layer more copies per vertex than the other layers. This yields a smaller explicit family and a larger exponent. Both results are **written extensions** of the proof. They use the [finite probability lemma](Fragments.md). Neither is an upstream Lean theorem or a counterexample to one.

Take $\ell=\lceil\log_2 w\rceil$, $k=8w\ell$, $M=2^k$, $n=k+1$ and $N=1+(w+1)n$. Keep the [moves, scoring, rows and columns of Note 177](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L11-L37). At each vertex $v$ the range of copies is now determined by its count $L_v$. Let $m$ denote the number of input bits for WIN, or the number of clauses for its corresponding width-four formula. These two sizes agree up to constant factors.

| Family | Copies per nonfinal vertex | Copies per final vertex | Size $m$ | Lower bound on length or size |
|---|---:|---:|---:|---:|
| Published | $320nw^2\ell$ | $320nw^2\ell$ | $\Theta(w^{10}\ell^7)$ | $2^{\Omega(m^{1/10}(\log m)^{3/10})}$ |
| Modified | $C=32768w\ell$ | $nC$ | $\Theta((w\ell)^6)$ | $2^{\Omega(m^{1/6}/\log m)}$ |

The lower bounds apply to monotone Boolean circuits for the respective WIN function and to standard or two-premise semantic cutting-planes refutations with coefficients of absolute value below $2^{k/3}$. Both families retain the linear-size monotone real upper bound and the linear-length refutation with $O(k)$-bit numbers. The second line has exponent $1/6-o(1)$ in the notation of the note. It makes no such claim about the published family.

## 1. A quantitative triangle bound

Put $c=w/128$ for the published family and $c=2$ for the modified family. Use $w\ge256$. Let $Q=\sum_v L_v$ and $\theta=(c(Q+1))^{-w}$. The only changes to the [adversary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L58-L94) will be its probability bounds and the way fresh successor numbers are chosen. In particular **we do not assume the modified game satisfies the original [copy-count hypothesis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L5-L9)**.

For either family every complete [triangle-dag](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L40-L53) with at most $2^{k/2}$ row scores per node has more than $c^w/8$ nodes.

### Row and column losses

Replace the row cap for prescribed labels on a set $J$ of free vertices by
$$
\prod_{v\in J}\frac{c}{L_v M}.
$$
This is a separate parameter change for this lower-bound proof. The [generated-wire example](Generated.md) uses the original cap throughout.

* [Attainment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L7-L17) fails on at most $c^{-w}$ of all rows. Otherwise for the exceptions $Z$, maximize $c^{-|\alpha|}\mu(Z\mid\alpha)$ over partial rows. The maximizing domain has fewer than $w$ vertices. Extending by any disjoint prescription shows that uniform sampling from $Z$ extending $\alpha$ meets the displayed product caps, since the ambient labels are independent and uniform. The minimum-score member therefore attains its score. This proves the estimate even when uniform subsets are required.
* For a fixed set of pins and nonempty shifted subset, each common-translation class of labels has at most one [lowest attaining assignment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L20-L29) per score. Each class has a unique representative with minimum shifted potential zero. Copies stay fixed and potentials have the same range at all vertices. Thus the extra shifting loss is at most
$$
2^{k/2}(2N+1)^w w/M \le (82/w)^w\le c^{-w}.
$$
Indeed $N<20w^3$, $w\le2^w$ and $2^{k/2}=2^{4w\ell}\ge w^{4w}$. The [standard estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L44-L52) for $N$ only use $n,w$.
* For columns the [per-domain density argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L32-L43) gives total loss at most $(Q+1)^w\theta=c^{-w}$, since there are at most $(Q+1)^w$ domains of size at most $w$.

### Answering row-dependent requests

In the [extension lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L82-L94) a state fixes the labels of $I$, $|I|\le w$, and the column entries at their true copies. It is safe and rooted. The row law obeys the product caps outside $I$, and the columns have conditional density greater than $\theta$ over the fixed entries. The set $J(x)$ of new vertices is disjoint from $I$, can depend on the sampled row and has size at most $2w$.

Use the paper's new gaps. Assign zero at a new root, the predecessor's gap at a successor of a fixed vertex, and one otherwise. This uses only the fixed information. A rooted zero-gap path on $I$ ends by layer $w-1$, so a new final vertex has positive gap. At each new true copy request $q_v=p_v+z_v$. At a final vertex request the [highest differing bit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L31-L38) as $s_v$.

Here is the important change at other vertices. Conditional on the row, choose a **uniform injection** from the new nonfinal vertices to the numbers in $[n]$ excluding all numbers of vertices in $I\cup J(x)$ and all successor numbers already used by nonfinal vertices of $I$. At most $4w$ numbers are excluded. These are precisely the kinds of restrictions in [the Lean construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L62-L99). Every injection gives valid answers. No new successor hits a vertex already in sight or merges with another successor. The only new arcs on $I\cup J(x)$ can therefore go from $I$ to $J(x)$, with equal gaps by construction.

For $a$ prescribed nonfinal answers, the probability of their specified successor numbers conditional on any compatible row is at most $(2/n)^a$. Indeed expose those $a$ images first. At each choice at least $n-6w\ge n/2$ numbers remain. No independence between the images is assumed.

Each requested copy and potential fixes the corresponding row label because $z_v$ is fixed. Two distinct copies of one vertex cannot both be requested. Thus the probability that the random partial column contains $j$ prescribed answers is at most $\delta^j$, where

$$
\delta=\begin{cases}
c/(LM) & \text{published, with common count }L,\\
2c/(nCM) & \text{modified}.
\end{cases}
$$

For the published case ignore the random injection gain. For the modified case every nonfinal factor $c/(CM)$ gains $2/n$, while every final factor is already $c/(nCM)$. This bound uses the **joint** distribution of the row and the fresh injection. The row-dependent domain only restricts the compatible rows further.

### Checking the probability lemma

Apply [the finite lemma](Fragments.md) on the unfixed copies with alphabet size $q=2nM$, $d=2w$, $s=1+\lfloor\log_2 d\rfloor\le\ell+2$ and $h=16w\ell$. We have $2h+s\le33w\ell$. In the two cases the upper bounds on $64q\delta(2h+s)$ are respectively
$$
\frac{4224}{128\cdot320},\qquad \frac{16896}{32768},
$$
both below one. Every modified copy count is at most the published count for $w\ge256$. Consequently $c(Q+1)\le2^{15\ell}$ by the [published estimate on $4NL+4$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L54-L70) and $c\le w$. The lemma bounds the missed fraction by
$$
s\,2^{-16w\ell}\le2^{-15w\ell}\le\theta.
$$
Since the state's column density is strictly larger, one such column grants a supported request. Its originating row and injection give the required safe pair. This proves extension in both models.

### From extension to length

Follow the [paper's final descent](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L97-L116). For clarity, prune successively from all rows and columns using the modified caps and threshold. With at most $c^w/8$ nodes, at least $3/4$ of all rows and $7/8$ of all columns remain. These give a state with empty pins by uniform sampling, since $c\ge2$. Append a duplicate of the complete node, with the original as both premises, and consider the first node containing a state among its **incoming** survivors.

A leaf is impossible by extension on its at most two weight vertices and the [safe-bit property](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L73-L80). At a union use extension on the union of both premises' remembered vertices outside the current pins. At least one premise contains the resulting pair. Its own remembered pins are safe, and the pair survived that premise's pruning. On those pins shift down together the zero-gap vertices no longer reachable from the root. This introduces positive gaps there and preserves equality on each arc, since a zero-gap arc joins either two reachable or two unreachable vertices by injectivity of successors. No final vertex is shifted. The shift does not change copies. Attainment supplies rows above the selected score, and column density supplies columns below it on the same fixed entries. This gives an earlier state, a contradiction. These safety arguments use no copy counts. The weighted version may restrict to its law's support at each step.

## 2. Sizes, upper bounds and transfers

For the modified game the number of weights is
$$
W=C+nC^2+(w-1)n^2C^2+n^3C^2+n^2C .
$$
The terms count starts, first moves, intermediate moves, moves to the last layer and finishes. Thus $(k+2)W=\Theta((w\ell)^6)$. The published family's [weight count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Formula.lean#L29-L39) gives $\Theta(w^{10}\ell^7)$ bits.

The [backward induction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/formula.tex#L13-L17) just ranges over the available copies at each vertex. One sum per possible move or start, then binary minima and maxima over the relevant choices, use $O(W)$ gates. A value sums at most $w+3$ encoded words, so $K=k+2+\lceil\log_2(w+3)\rceil$ bits suffice. Building the words and comparing the output to $2M(w+3)$ gives a linear-size monotone real circuit. As in [the circuit transfer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/formula.tex#L95-L105), each input or gate gives a triangle. The output covers every pair since the true copies win on rows and following successors loses on columns, independently of the copy counts. With at most $2^{k/2}$ values per wire, length including inputs is greater than $c^w/8$. Subtracting a polynomial number of input and constant wires does not change the displayed asymptotic bounds.

Apply [the two-encoding formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/formula.tex#L19-L45) to this same number circuit. It has width at most four and $\Theta(WK)$ clauses and variables, including one comparison clause per actual input bit. The [linear-length proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/formula.tex#L61-L93) is local to sums, minima, maxima and the comparisons. The [formal short-refutation lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/ShortRefutation.lean#L68-L78) likewise takes an arbitrary number circuit, with $0<T<2^K$. Its coefficient and right-side bounds have $O(K)$ bits. For a [two-premise semantic refutation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/formula.tex#L47-L59), evaluate the two halves on rows and columns respectively. Every line gives a triangle of falsifying pairs, and its row scores have range size at most $O(WK\,2^{k/3})+1\le2^{k/2}$ eventually. This count places no bound on right sides. The comparison axioms are leaves, other axioms have empty triangles, and semantic implication gives the two-premise cover. Ordinary refutations also satisfy these rules. The same lower bound follows.

Both families can be listed in polynomial time in unary $w$, by looping over layers, vertices, copies, gates and bit positions in their indicated ranges. Evaluation is polynomial by backward induction on $K$-bit integers. Indexing by $w=i+2$ gives sizes at least $i$. Finally $\log m=\Theta(\ell)$ in both families. For the first, $\log_2(c^w/8)=\Theta(w\ell)$, and for the second it is $w-3$. These give the two bounds in the table.

[Probability lemma](Fragments.md) · [Finite checks](fragments.py) · [Output](fragments.log). The check does not formalize the asymptotic argument or alter the pinned source.
