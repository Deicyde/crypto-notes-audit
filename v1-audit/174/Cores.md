# Note 174 · How often does the title bound actually fail?

**The leading exceptions have exactly 15-line proofs.** In the [title statement][goals], fix $0<\varepsilon<1$ and $0<\delta<\varepsilon/10$. Draw $m=\lfloor n^{2-\varepsilon}\rfloor$ independent three-literal clauses as in [the paper][intro]. The probability that the formula is satisfiable **or** has a parity-resolution refutation shorter than the stated bound is

$$
(1+o(1))(3/4)^8 n^{-1-8\varepsilon}.
$$

Conditional on this exceptional event, with probability tending to one, eight of the sampled clauses form a full binary decision tree on seven distinct variables. They have a refutation of minimum possible size in both systems. By contrast, the [expansion step][random] fails with probability asymptotic to $6n^{-3\varepsilon}$. Almost all its failures can be removed by a restriction.

This tests a possible gap in the high-probability argument. The result **supports** Theorem 1.1. Neither version claims that all formulas are hard. The calculation below uses the paper's deterministic [Theorem 9.1][expand] as an input. Only the exception count and the restriction argument are new checks here.

## Keep the same constant when expansion fails

Fix $k\ge3$, $n\le m=o(n^{k-1})$, $d=k-2$, $t=(n^{k-1}/m)^{1/d}$, $\gamma=1/\log_2 n$, $L=2^k$. Let $A=2^k e^3$ and let $T=t/(2A)^{1/d}$ be the [paper's cutoff][union]. [Lean's cutoff][margin] $t/(2A)$ is no larger. Use the original $n$ variable names throughout. The [sample][sample] permits repetitions and [expansion][def] counts positions. Each signed clause on $k$ variables, ignoring order, has probability $1/N$ with $N=2^k\binom nk$.

For a set $R$ of positions put $D(R)=(1+\gamma)|R|-|V(R)|$ where $V$ denotes the union of its variable sets. Write $B=2^{1/(2d)}$. The [paper's union bound][union] at each $j\le BT$ is

$$
\Pr[\exists R,\ |R|=j,\ D(R)>0]
\le [A(j/t)^d]^j\le 2^{-j/2}.
$$

Indeed the bound before substitution for $j/t$ still applies since $BT\le n/2$ eventually. Thus except with probability $\exp(-\Omega_k(t))$, no positive deficiency occurs for $(B-1)T\le j\le BT$.

Choose a **smallest** maximizer of $D(R)$ for $|R|\le BT$. It then has $|R|<(B-1)T$, including the empty case. If $R$ is satisfiable, fix all of $V(R)$ to a satisfying assignment. Delete true clauses and false literals. For any $j\le T$ remaining clauses with original positions $J$,

$$
0\ge D(R\cup J)-D(R)=(1+\gamma)j-|V(J)\setminus V(R)|.
$$

So the residual clauses expand through the **original** cutoff. Their widths can change, which [Theorem 9.1][expand] explicitly allows.

A short refutation would survive this restriction. First [convert ordinary resolution if necessary][convert]. In each parity equation delete the assigned variables and adjust its right side. Discard true lines and false constant disjuncts. The [semantic rule][rule] remains valid by extending each residual assignment with the fixed bits. If just one premise remains, use it twice. If both were true, the consequence was true too. The empty conclusion survives. Hence the original proof must have at least the size guaranteed by Theorem 9.1 on the residual formula.

## What can force a short proof?

If $R$ is unsatisfiable, take an inclusion-minimal unsatisfiable subfamily of $j$ clauses. It has $j\ge L$ since a clause excludes only $1/L$ of the cube. It uses at most $j-1$ variables. To see this, maximize $|U|-|V(U)|$ over its subfamilies. The maximum is positive by Hall's theorem, since a matching of all clauses to distinct variables would satisfy them. The clauses outside a maximizer can be matched to variables outside its support by the same difference calculation as above, with $\gamma=0$. A proper maximizer could therefore be satisfied and extended, contrary to minimality.

For $L\le j\le BT$ the probability of any $j$ positions on at most $j-1$ variables is bounded by

$$
\binom mj\binom n{j-1}\left(\frac{j-1}{n}\right)^{kj}
\le \frac jn [e^2(j/t)^d]^j.
$$

Summing from $L+1$ gives $O_k(n^{-1}t^{-d(L+1)})$. Factor out the first $L+1$ powers of the bracket. The rest decays geometrically since $e^2(BT/t)^d<1$, absorbing the remaining polynomial in $j$. For $j=L$ and at most $L-2$ variables the same fixed-size count gives $O_k(n^{-2}t^{-dL})$.

Thus only $L$ clauses on $L-1$ variables can contribute at leading order. The exceptional $\exp(-\Omega_k(t))$ term above is also negligible whenever the original line bound $S=2^{c(t/\log_2^3 n)^{1/10}}$ exceeds $2L-1$, since then $t\gtrsim_k\log^3 n$ for the fixed proof constant. When $S\le 2L-1$, the line bound cannot fail. In the ancestor graph of an empty line there must be at least $L$ input lines by soundness and the excluded fraction. With at most two predecessors per inference, connectivity then requires at least $L-1$ further lines. This also handles the [weak endpoint](README.md).

## The smallest likely exceptions are rigid

Exactly $L$ unsatisfiable clauses exclude disjoint subcubes covering all assignments. Choose a uniform assignment, record its unique violated clause, and let $v_x$ be the column of conditional means of the sign bit $(-1)^{x}$ given this clause. Entries are $0$ for a free variable and $\pm1$ for a fixed one. Each clause has probability $1/L$. The columns for used variables are nonzero, orthogonal to the constant column and mutually orthogonal, since conditional on a violated clause the remaining bits are independent. Thus there are at most $L-1$ used names.

At equality, normalize the columns together with the constant to obtain a square orthogonal matrix. Each row for clause $C$ has squared length one, so

$$
\sum_{x\in C}\frac1{d_x}=1-\frac1L
$$

where $d_x$ counts the clauses using $x$. The reduced denominator on the right is $L$, a power of two. If all the $d_x$ in the row were smaller than $L$, their least common multiple could not be divisible by $L$. Hence some variable occurs in every clause.

Split on that variable. Each half is a partition by $L/2$ clauses of width $k-1$, so uses at most $L/2-1$ remaining variables. Equality forces both halves to attain this bound with disjoint names. This also makes the splitting variable unique. Recurse down to width zero. The resulting full depth-$k$ binary tree has $L-1$ distinct internal names, with children indexed by the assigned bit. Conversely each such labeling supplies these clauses by excluding the root-to-leaf paths. Resolving siblings from the bottom up costs exactly $2L-1$ lines including the inputs.

## Count actual draws, including overlaps

Write $(a)_r$ for a falling factorial. Count labeled trees with a distinct sample position for each leaf. The expected number is

$$
\lambda=\frac{(n)_{L-1}(m)_L}{N^L}
\sim \frac{(k!/2^k)^L}{n\,t^{dL}}.
$$

The probability of at least one occurrence is asymptotic to $\lambda$. Given a specified occurrence, a second one sharing $r<L$ positions has $O_k(n^{L-1-r})$ possible labelings once the shared leaves are specified. Indeed any nonempty proper set of $r$ leaves visits at least $r$ internal names. Its path union has $r-1$ binary branches and at least one unary branch since some leaf is missing. Each shared clause fixes the names on its path up to a bounded permutation. The other slots give a factor at most $(m/N)^{L-r}$, leaving $O_k(n^{-1}t^{-d(L-r)})=o(1)$, also valid at $r=0$. Sharing all positions gives the original occurrence by uniqueness. Thus the second factorial moment is $o(\lambda)$.

Combining the two bounds gives failure probability $(1+o(1))\lambda$ whenever $2L-1<S$ and the threshold is no larger than the one obtained by applying Theorem 9.1 at $T$. For the title case $k=3$ the [upstream comparison][title] places $2^{n^{\varepsilon/10-\delta}}$ in that range eventually. The extra satisfiability event has probability at most $2^n(7/8)^m=o(\lambda)$.

For comparison, the first possible positive deficiency is at $j=k$ for large $n$, and occurs precisely when $k$ positions have identical **supports**, regardless of signs. Its expected count is $\binom mk\binom nk^{1-k}\sim(k!)^{k-2}t^{-dk}$. Given one such tuple, another with $1\le r<k$ shared positions contributes $O_k((m/\binom nk)^{k-r})=o(1)$ and disjoint tuples are independent. Larger witnesses have probability $O_k(t^{-d(k+1)})$ by summing the first union bound as before. This yields the claimed $6n^{-3\varepsilon}$ at width three.

## Independent finite checks

Run **python3 -B cores.py** and compare [the log](cores.log). The [script](cores.py) enumerates every partition into eight three-literal violation cubes on up to seven names, fixing the clause violated at zero up to name permutations. On seven names exactly 5,040 partitions use them all. It reconstructs each representative tree and checks every proper leaf subset.

It also tests whether a partition admits a 15-line proof. At equality the ancestor graph is a full binary tree. The falsifying sets at its nodes must be the unions of the descendant leaf cubes, since any missing point would be lost at the root. In parity resolution these sets are affine. Two disjoint nonempty affine spaces merge to an affine space exactly when they have the same direction, because the two pieces must be parallel hyperplanes in their union. For ordinary resolution the union must also be a coordinate subcube, which permits the corresponding pivot. The script tries all partners of a smallest remaining piece. For these eight-clause partitions the two tests agree, including 40 partitions using four names where neither system reaches 15 lines.

Finally, 162 small support samples test the restriction inequality at $n=m=16$, $\gamma=1/4$, inspecting through six positions to retain expansion through three. The checks use reduced cutoffs. They do not estimate rare-event probabilities. The counting argument is by hand. We also [proved the restriction step in Lean](Restrict.lean) against the original parity-resolution definitions. For every partial Boolean assignment and every refutation of the original formula, the remaining formula has a refutation with no more lines. Input clauses drop assigned false literals. A derived equation may retain a false constant disjunct, which does not change its meaning. The transformation preserves the empty line even when input clauses or earlier premises disappear.

Set **SOURCE_ROOT** to the absolute path of the pinned checkout and export it. Run **bash replay.sh** here and compare [the axiom report](Restrict.log). The [script](replay.sh) rebuilds the three shared definition modules in a temporary directory. It does not rebuild Theorem 9.1.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/intro.tex#L11-L23
[goals]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L37-L51
[random]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Random.lean#L60-L95
[margin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Random.lean#L19-L25
[title]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Random.lean#L97-L113
[expand]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L69-L74
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/expansion.tex#L53-L63
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/RandomCNF.lean#L12-L24
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Expansion.lean#L5-L20
[convert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution/Basic.lean#L46-L55
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L19-L37
