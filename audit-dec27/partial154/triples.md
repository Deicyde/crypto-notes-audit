# An exponential bound from permutations of disjoint triples

The [paper's Theorem 1.1][main] and [Lean statement][lean] require the entire perfect matching polytope as output. Consider the weaker task of getting the right infimum for all zero-one edge prices. We show that even **one** particular query, together with necessary lower inequalities and a local symmetry assumption, forces exponential order. The assumption concerns the lift. Symmetry of its image alone is insufficient for this proof.

Let $d=8^8$, $v=2m\ge128$ with $m$ a perfect square, $N$ even and $N\ge 9(d-1)v+10$. Fix $3((d-1)v+1)$ disjoint triples of vertices in $K_N$. Consider an [order-$r$ formulation][form] with output $x=\psi(Y)$ on the unordered edges. In each triple take two distinct transpositions, each fixing every vertex outside that triple. For each such swap $\sigma$ require **some** orthogonal matrix $U$ whose conjugation maps the feasible matrices onto themselves and satisfies
$$
  \psi(UYU^{\mathsf T})=\sigma\psi(Y)
$$
there. Different choices of $U$ need not obey any group relations.

There is a fixed partial matching $P$ exposing $v$ vertices $R$ for which the following conditions suffice.

* Every output is nonnegative and has incident weight at least one at every exposed vertex.
* Every output satisfies $x(\delta(X))\ge 1$ for every set $X$ choosing one vertex in each triple and no others.
* Some feasible output spends at most $v/2+\eta$ on edges outside $P$, for some $0\le\eta<1/2$.

Then
$$
 \boxed{(r+1)^2\ \ge\ 2^{\lfloor v/64\rfloor+1}.}
$$
Exact infima for all binary objectives imply all three conditions. Use singleton edges, stars, odd cuts and finally the price zero on $P$ and one elsewhere. Any perfect matching needs at least $v/2$ paid edges, and pairing the exposed vertices attains this. A positive tolerance allows the infimum over the formulation to be unattained. No upper bound on the coordinates on $P$ is assumed. Taking $m=\lfloor\sqrt{(N-10)/(18(d-1))}\rfloor^2$ gives $v=\Omega(N)$ for sufficiently large even $N$. The constants here are asymptotic.

## Building one fixed partial matching

Use the [regular bipartite multigraph][graph] with expansion $h=d/4$. Give one exceptional node charge $\tau=0$ and all other nodes charge one. The total charge is odd. Assign a bit $z_e$ to every edge, distinguishing parallel edges. At each node $u$ list its $d$ incident bits followed by a violation bit
$$
 b_u=\tau(u)\mathbin{\mathrm{xor}}\bigoplus_{e\ni u}z_e.
$$
At the exceptional node append one further zero. The ordinary lists have odd length and an odd number of ones. The exceptional list has even length and an even number of ones. Thus all lists have an even number of zeros.

To encode a list of length $\ell$, use $\ell-2$ gates. A gate on three port bits $a,b,c$ requires an odd number of ones. When more than three entries remain, form a gate using the first two entries $a,b$ and the bit $c=\mathbf1_{a=b}$. Pair that third port with the first port of the next gate, continuing on the list obtained by replacing $a,b$ with $c$. This preserves the parity of the number of zeros. The final three entries give a valid gate. [Ports.lean](Ports.lean) proves this criterion in both directions with the exact gate count.

Each gate uses three triples. Regard them as the corners of a triangle. Each triple has its designated port and two further positions for the incident sides. Pair the two positions corresponding to each side. Mark exactly one vertex in each triple while giving equal bits to paired positions. If all three ports are marked, mark no side. If only one port is marked, mark both ends of the side joining the other two corners. This fixes the marks as a function of the list at a single node.

Include in $P$ all side pairs, all consecutive carry pairs and the pair of ports for each graph edge. Pair the exceptional extra zero with one outside vertex. Leave all $v$ violation ports exposed. There are $(d-1)v+1$ gates and hence an odd number of triples. The layout uses $9(d-1)v+10$ vertices including the outside vertex. Pair the even number of remaining vertices arbitrarily. No choices of pairs depend on $z$.

The marked set $X(z)$ is an admissible odd row. Every pair of $P$ has agreeing bits, and $|X(z)\cap R|=V(z)$ counts violated equations. Every individual triple's mark is a function of at most $d$ variables, even when that triple contains a carry.

## Making the certificates respect each swap

Reduce to the common support of a maximum-rank feasible matrix as in the [support and separation argument](symmetric.md#simultaneous-row-certificates-for-the-lift). This support is preserved by each $U$. For every admissible row $X$ take all pairs $D\succeq0$, $\mu\ge0$ such that
$$
 \psi(Y)(\delta(X))-1=\operatorname{tr}(DY)+\mu
$$
for **every feasible** reduced $Y$. This set is nonempty by that argument, closed and convex. Choose its unique minimizer of $\|D\|_F^2+\mu^2$, which exists by coercivity. Conjugating the first component by the restricted $U$ bijects this set with the one for $\sigma X$, since the map on feasible matrices is onto and $\sigma$ relabels the cut. This preserves the norm. Uniqueness therefore forces covariance of the minimizers and of the principal square roots
$$
 R_X=\operatorname{diag}(D_X,\mu_X)^{1/2}.
$$
Consequently the span $W$ of the entries of $R_X$ as functions of $X$ is invariant under each swap. Its dimension is at most $(r+1)^2$. It is the permutations acting on the **rows** that generate the full product of symmetric groups. This avoids the need for a representation on the lifted matrices.

## The degree contradiction

Apply the [invariant span argument](symmetric.md#the-invariant-span-argument) to the product of three-point slices. Averaging over each triple or subtracting that average decomposes each entry into components depending on sets of triples. A nonzero component centered in $s$ triples costs at least $2^s$ dimensions. In this case a transposition fixing any specified row swaps its two unmarked vertices in the triple. This supplies the stabilizer used in the sign-switching step. [Orbit.lean](Orbit.lean) isolates the linear algebra of this step.

Assume the displayed bound fails. Each entry is a sum of functions of at most $\lfloor v/64\rfloor$ triples apiece. Substituting $X(z)$ gives degree at most $d\lfloor v/64\rfloor$ in the edge bits. Fix just one near-optimal $Y$ from the third condition and put $B=\operatorname{diag}(Y,1)$. The cut slack is the sum of squares of the entries of $B^{1/2}R_{X(z)}$.

Use the [paid-edge identity](fourier.md#obtaining-the-identity-from-binary-prices) with $|R|=v$ in place of $2v$ and tolerance $\eta$. By [Residual.lean](Residual.lean) the slack plus the following correction equals $V(z)-1+2\eta$ on these rows. With $w$ equal to $x$ off $P$ and zero on $P$, the correction is
$$
  2 w(E(X)) + \sum_{i\notin X}(\deg_w(i)-\mathbf1_{i\in R})+
        v+2\eta-2\sum_e w_e.
$$
Here $E(X)$ consists of the edges with both ends in $X$. Each edge term, each vertex term and the last constant are nonnegative. The square root of each summand is a function of at most $2d$ edge bits, so has degree at most $2d$ on the Boolean cube. Since $v\ge128$, both degree bounds are at most $hv/16=dv/64$. The [paper's functional][pe] is nonnegative on all these squares, sends $1$ to $1$ and sends $V$ to zero. It would give $0\le-1+2\eta<0$, a contradiction.

This is a written proof with selected Lean checks. It neither establishes the binary-value lower bound for arbitrary lifts nor gives a counterexample to the original theorem.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/intro.tex#L12-L18
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L18-L38
[form]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L13-L17
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L51-L59
[pe]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L67-L79
