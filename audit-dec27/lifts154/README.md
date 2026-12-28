# Note 154 · What would a small SDP for zero-one matching prices have to return?

**Theorem 1.1 passes this check.** Its [paper statement][main] and [Lean statement][statement] require a projection onto the perfect matching polytope, for sufficiently large even orders. This is stronger than getting the right objective value on a restricted set of prices. We revisited the [open case in the previous comparison][previous], where every edge costs either zero or one and *only* the minimum value matters.

Here is a consequence of [Theorem 5.3(a)][rank]. Suppose that for each even $N$, a fixed semidefinite program of size $2^{o(N)}$ returned every such minimum within a fixed additive error on $K_N$. **For exponentially many choices of a perfect matching $W$ to price at zero, every near-optimal output would have exponentially large positive coordinates on linearly many edges of $W$.** This holds even for signed outputs and for infima approached only in the limit. In particular the exponential lower bound applies to binary prices alone if every such query admits a near-optimal output with coordinates bounded by $2^{o(N)}$.

This does not decide whether a small formulation exists with unrestricted outputs. A [follow-up with local symmetry](../partial154/README.md) removes the coordinate bound for exact values when the required permutations lift to orthogonal conjugations. Below we exhibit projections that get every binary value exactly and force large coordinates. They use large formulations. The earlier [two-menu comparison][both] tests another price level as well. Neither [finding 7 nor finding 39][prior] changes the rank theorem used here.

## A finite bound

Write $x(A)=\sum_{e\in A}x_e$. Let $K$ be an [affine image of a spectrahedron][def] of order $r$ on the unordered edges of $K_N$. Suppose that for each edge set $A$,
$$
\left|\inf_{x\in K} x(A)-\min_{W\ {\rm perfect}}|A\cap W|\right|\le\eta,
\qquad \eta\ge0.
$$
The same $K$ works for every $A$. In particular $x(A)\ge-\eta$ for every $x\in K$ and every $A$. Taking $A$ to be all negative coordinates of $x$ shows their total magnitude is at most $\eta$. **Exact binary prices already force nonnegative outputs.**

Fix $\delta>0$ and an integer $t>3\eta+\delta$. Let $n$ be sufficiently large and even with $tn\le N$. Use $t$ disjoint copies of the [degree-three graph][graph] $\Gamma_n$, with $m\le 3n/2$ edges each, and pair the remaining vertices. Write $F$ for all edges outside the copied edges and the designated padding pairs. For each perfect matching $M$ of $\Gamma_n$, let $W_M$ consist of its $t$ copies and the padding. Choose **any** $x_M\in K$ with $x_M(E(K_N)\setminus W_M)\le\eta+\delta$. Such points exist since the correct price is zero. In particular all points within $\delta$ of the infimum qualify.

For each edge $e$ of $\Gamma_n$ let $Z_{Me}$ be the sum of $x_M$ on its copies. Fix $B\ge t$. For every column $M$, choose an exceptional set $H_M$ with
$$
\{e\in M:Z_{Me}>B\}\ \subseteq\ H_M\ \subseteq\ M.
$$
If the sets $H_M$ come from a list of $A$ possibilities, then
$$
\boxed{B A (r+3+3m)\ \ge\ (t-3\eta-\delta) 2^{bn}.}
$$
Here $b>0$ is the exponent in Theorem 5.3(a), with the same graph chosen before the shift. When all tested minima are attained, $\delta=0$ works as well for choices that meet the displayed cost test.

### Which binary inequalities suffice?

For an odd vertex set $U$ of $\Gamma_n$ let $D$ consist of the graph edges crossing $U$. Charge one on $F$ and on all copies of $D$, and zero elsewhere. In each copy both $U$ and its complement are odd. A genuine perfect matching must leave each of these $2t$ disjoint odd sets at least once. Every crossing uses a charged edge, and each charged edge serves at most two sets. So the true minimum is at least **$t$**, even with cross-copy edges and padding. This sharpens the $t/2$ used for this test in the earlier comparison. We only count crossings on genuine matchings.

Put
$$
z_{Me}=Z_{Me}/B,\quad f_M=x_M(F)/B,\quad
L=(t-\eta)/B,\quad \alpha=(t-3\eta-\delta)/B,\quad w_{Me}=\mathbf1_M(e).
$$
Then $0<\alpha\le1$. The price inequality just proved gives an affine slack, nonnegative throughout $K$, whose value at $x_M$ is
$$
Q_{UM}=\sum_{e\in D}z_{Me}+f_M-L .
$$
The [source factorization lemma][lemma] gives this matrix a PSD factorization of order $r+1$. It only needs the finitely many chosen points. It does not assume boundedness or attainment.

### Recovering the shifted matrix

Fix one class $H_M=H$ and omit the column index in the formulas below. Set
$$
p_e=\begin{cases}0&e\in H,\\ \max(z_e-w_e,0)&e\notin H,\end{cases}
\qquad q_e=\max(w_e-z_e,0),\qquad
s=L-\alpha-f-\sum_e p_e .
$$
All three are nonnegative. Indeed $p$ is supported off $M$, since all oversized matched entries were put into $H$. On the nonmatching edges, clipping negative entries adds at most $\eta/B$ by testing exactly the copies of the edges with negative aggregate. The query defining $x_M$ gives $f+\sum_{e\notin M}z_e\le(\eta+\delta)/B$. Thus $f+\sum p_e\le(2\eta+\delta)/B=L-\alpha$.

The target is $|D\cap M|-\alpha$, exactly the [original slack matrix][slack] at shift $1-\alpha$.

* If $D\cap H=\varnothing$, the target equals $Q_{UM}+s+\sum_{e\notin D}p_e+\sum_{e\in D}q_e$. This uses $w_e=z_e+q_e-p_e$ on every tested edge.
* Otherwise it equals $|D\cap H|-\alpha+\sum_{e\in D\setminus H}w_e$. The first term is nonnegative because $\alpha\le1$.

In a fixed class the branch depends only on the row. Restrict the price factor to the first branch by putting zero on the remaining rows. Two nonnegative products account for $s$ and the second branch's constant. The three subset sums cost at most $m$ each, by expanding them into nonnegative products. The order is at most $r+3+3m$. Zero out columns outside this class, then take direct sums across the $A$ classes. By [Theorem 5.3(a)][rank] the order is at least $\alpha 2^{bn}$. This proves the box without taking a union of projected feasible regions or taking a limit of PSD lifts.

## How many queries force large coordinates?

Fix $\eta,\delta,t$ and let $n$ be the largest even integer with $tn\le N$. Take $B=t2^{bn/4}$. Choose $\lambda\in(0,1)$ sufficiently small and then $\kappa>0$ sufficiently small that
$$
\sum_{j\le\kappa n}\binom mj
\le \lambda^{-\kappa n}(1+\lambda)^m \le 2^{bn/4}.
$$
This is possible because $m\le3n/2$. Call a query easy if **some** qualifying point has at most $\kappa n$ oversized matched aggregates. Choose such a point for every easy query and use its oversized set as $H_M$. Give each other query its own set $H_M=M$. If there are $h$ other queries, the box implies
$$
 h\ \ge\ \frac{(t-3\eta-\delta)2^{bn}}{B(r+3+3m)}-2^{bn/4}.
$$
For $r=2^{o(N)}$, eventually $r+3+3m\le2^{bn/4}$, so $h=2^{\Omega(N)}$ in the lower-bound sense. Different $M$ give distinct price vectors. For each of these queries **every** qualifying point has more than $\kappa n$ different matched edges with aggregate above $B$. Each supplies a distinct free coordinate above $B/t=2^{bn/4}$. Conversely, if all queries are easy, the box directly forces $r=2^{\Omega(N)}$.

## Can binary prices themselves rule out the large values?

**No.** Take even $N\ge4$ and $C\ge N$. For every partial matching $P$ let $u_P$ be the barycenter of perfect matchings of the uncovered vertices, extended by zero, with $u_P=0$ when none are uncovered. Consider
$$
 K_C=\operatorname{conv}\{C\mathbf1_P+u_P:P\text{ a partial matching}\}.
$$
This compact polytope has a diagonal formulation by simplex weights. Each generator dominates a convex combination of true perfect matchings. Conversely choose a maximum matching $P$ among the zero-price edges. No free edge remains between uncovered vertices. Completing $P$ pays exactly $N/2-|P|$, the optimum. Thus all binary minima are attained exactly.

For any $W$, charge one outside $W$ and let $d_P$ be the resulting spend at the generator for $P$. If $P\not\subseteq W$ then $d_P\ge C$. Otherwise put $k=|W\setminus P|$. For $k=0,1$ the spend is zero, and for $k\ge2$ it is $k-k/(2k-1)\ge2k/3$. Consequently $|W\setminus P|\le1+3d_P/2$. At any convex combination spending at most $q$, the expected number missed is at most $1+3q/2$. Each free coordinate below $C/2$ corresponds to an edge missed with probability greater than $1/2$. At most $2+3q$ coordinates can be that small. Taking $C=2^N$ realizes the obstruction at every matching query with finite, attained values.

There is also a genuine unattained version. For each $P$ use $\lambda_P\ge0$ with $\sum_P\lambda_P=1$ and a PSD block
$$
 \begin{pmatrix}t_P&\lambda_P\\\lambda_P&s_P\end{pmatrix}.
$$
Project to
$$
 x=\sum_P\big((C\lambda_P+s_P)\mathbf1_P+\lambda_P u_P+t_P\mathbf1\big).
$$
All these conditions are affine equations and PSD constraints on one block diagonal matrix. The extra terms are nonnegative, with $\sum_P t_P>0$. Every nonzero binary objective strictly exceeds the true minimum. But choosing all weight on a maximum free matching, $s_P\to\infty$ and $t_P=1/s_P$, with all other blocks zero, gives the exact infimum. For the query charging the complement of $W$, the large values actually diverge as the spend $q$ tends to zero. Every generator with $d_P>0$ has $d_P\ge1$, so those generators have total weight at most $q$. Each remaining $P$ omits at most one edge of $W$. Among the remaining generators, at most one edge can be omitted with total weight greater than $1/2$. Thus for $0<q\le 1/4$, all but at most one free edge satisfy $\sum_{P\ni e}\lambda_P\ge 1-q-1/2\ge 1/4$. Cauchy–Schwarz and $\lambda_P^2\le s_Pt_P$ give
$$
 x_e\ge \sum_{P\ni e}s_P\ge\frac{1}{16\sum_P t_P}
 \ge\frac{|E(K_N)\setminus W|}{16q}.
$$
Neither construction has been shown to have a small formulation.

## Verification and limits

[Binary.lean](Binary.lean) checks the finite PSD argument using the pinned definitions and Lemma 5.2. `clipped_budget` handles signed aggregates. `one_class` and `partition` build and combine the factorizations. `sparse_identity` identifies the actual matrix on the graph's edge subtype, and `odd_price_bound` consumes its rank bound. Its inputs use the normalized values $z,f,L,\alpha$ above, $q=(\eta+\delta)/B$ and signed loss $\eta/B$. The copied graph construction, entropy estimate and projection examples are written proofs. The rank lower bound is an input, and we did not rebuild the proof of Theorem 5.3(a).

[The exact tests](check.py) enumerate all binary costs on four and six vertices for $K_C$, check the missing-edge estimate and selected PSD blocks, compute minimum prices on copied cuts with padding, and test both branches with signed rational aggregates. [Results](expected-python.log) describe the finite scope. No numerical optimization is used.

Use the pinned checkout, Python 3.10+ and Lean 4.34.1 via Elan.

```sh
SOURCE=/absolute/path/to/crypto-notes
AUDIT=/absolute/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build Shared.Algebra.Graphs.MultigraphDefs Shared.Complexity.Definitions.PolyTime \
  Shared.Probability.Fourier.Definitions Shared.LinearAlgebra.Definitions.Spectral
lake env sh "$AUDIT/audit-dec27/lifts154/replay.sh" "$SOURCE"
```

[The bundler](bundle.py) replaces imports and wraps sections in eleven pinned source files through `MatchingSDP.Formulations.Factorization`. It leaves definitions and proof bodies unchanged. The upstream bundle follows the project's lint settings. [Replay](replay.sh) treats warnings as errors for the new check and compares all nine axiom reports with [expected.log](expected.log). [The fresh run](verified.log) uses prebuilt shared dependencies. Setting `USE_CACHE=1` is optional when `LiftBase.olean` is already available.

[previous]: ../../v1-audit/154/Matching.md
[both]: ../../v1-audit/154/README.md
[prior]: ../../formula-matching/Witness.md
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/intro.tex#L12-L18
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L18-L38
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L26-L51
[slack]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Definitions.lean#L91-L95
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L26-L38
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Matching.lean#L18-L56
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Formulations/Factorization.lean#L67-L102
