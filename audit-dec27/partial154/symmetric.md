# Independent permutations within gadgets force exponential order

**A fixed semidefinite lift with the symmetry described below needs exponential order to return the exact matching values for binary prices.** This holds without bounds on output coordinates and without attainment. The main argument uses independent permutations inside disjoint blocks of constant size. A refinement below needs only even permutations in each block. The argument imposes no symmetry on the selected near-optimal outputs.

Use the [expander from Note 154][graph] and the [rows, columns and correction in the Fourier argument](fourier.md). Recall $d=8^8$, $h=d/4$, $v=2m\ge128$ with $m$ a perfect square, $L=(d+4)/2$, and $g=d+2L=2(d+2)$. The $v$ gadgets $C_u$ have $g$ vertices apiece. Let
$$
  \mathcal G=\prod_{u=1}^v \operatorname{Sym}(C_u)
$$
act on the $N\ge gv$ vertices, fixing the padding. Assume an order-$r$ [formulation][def] $K=\psi(\mathcal L\cap\mathbb S^r_+)$ has an orthogonal representation $\gamma\mapsto U_\gamma$ of this group. For every feasible $Y$, require $U_\gamma YU_\gamma^{\mathsf T}$ to be feasible and its projection to equal $\gamma\psi(Y)$, where the group permutes edge coordinates. Then
$$
  (r+1)^2\ \ge\ 2^{\lfloor v/64\rfloor+1}.
$$
For each sufficiently large even $N$ one can take $m=\lfloor\sqrt{N/(2g)}\rfloor^2$, so $gv\ge N/2$. Invariance of the output set alone does not supply the assumed action on the lift.

## A fixed number of marks per gadget

Restrict the cut rows to the product of slices
$$
 \mathcal X=\prod_u\{x^u\subseteq C_u:\ |x^u|=d+\tau(u)\}.
$$
Each such row still has odd total charge. For every column $\phi$ and every assignment $z$ of expander edge bits, keep the [named bits from Note 154][gadget]. At node $u$ their weight $b_u$ has parity $\tau(u)$ and is at most $d+1$. Since $d$ is even, $0\le d+\tau(u)-b_u\le d$. Mark both vertices of exactly $(d+\tau(u)-b_u)/2$ decoy pairs, using the first pairs in a fixed local order. There are $L-1\ge d/2$ available. This gives a planted row $x_\phi(z)\in\mathcal X$. Each gadget's row depends only on its $d$ incident edge bits.

## The invariant span argument

Suppose on these planted entries we have the identity
$$
  \operatorname{tr}(A_x B_\phi)+C_\phi(x)=V(z)-1+\varepsilon
$$
from [the finite claim](fourier.md), where $V$ counts violations, $0\le\varepsilon<1$, and the correction is a sum of nonnegative functions each depending on at most two bits. Suppose $A_x=R_xR_x^{\mathsf T}$ and that a real space $W$ of functions on $\mathcal X$ contains the entries of $R_x$ as functions of $x$ and is invariant under $\mathcal G$. We prove
$$
  \dim W\ge 2^{\lfloor v/64\rfloor+1}.
$$
There is no Fourier sparsity premise.

Let $P_u$ average over the symmetric group in coordinate $u$. This averages over the whole local slice by transitivity. The operators commute and preserve $W$. Expanding the product of $P_u+(I-P_u)$ writes each $f\in W$ as a sum of components
$$
  f_S=\prod_{u\in S}(I-P_u)\prod_{u\notin S}P_u f .
$$
Each $f_S$ depends only on the gadgets in $S$ and satisfies $P_u f_S=0$ for every $u\in S$.

If $f_S\ne0$, then $\dim W\ge 2^{|S|}$. For each $u\in S$ in turn, choose a transposition $\sigma_u$ whose operator $I-\sigma_u$ leaves the current vector nonzero. This is possible because transpositions generate the symmetric group, and a nonzero vector with zero average in this coordinate cannot be invariant. Previous differences commute with all operations in the next coordinate, so the zero-average property persists. The vector $\prod_{u\in S}(I-\sigma_u) f_S$ is then nonzero and has eigenvalue $-1$ for each $\sigma_u$.

One can switch any of these signs to $+1$ without changing the other signs. Given a nonzero joint eigenvector $b$ with negative sign at $u$, there exists a local permutation $\gamma$ with $(I+\sigma_u)\gamma b\ne0$. Otherwise $\gamma^{-1}\sigma_u\gamma b=-b$ for every such permutation. Thus every local transposition would negate $b$. Every row in the fixed slice is fixed by a local transposition, for example a swap of two marked vertices. Evaluating $b$ at each row would give $b=0$. The new vector has positive sign at $u$ and keeps every other sign by commutation. Iterating gives nonzero vectors for all $2^{|S|}$ sign patterns. They are independent since the products of the projections $(I\pm\sigma_u)/2$ isolate them.

Now suppose $\dim W<2^{\lfloor v/64\rfloor+1}$. Every surviving component involves at most $\lfloor v/64\rfloor$ gadgets. Fix any column $\phi$. Under the substitution $x=x_\phi(z)$ each entry of $B_\phi^{1/2}R_x$ therefore has degree at most $d\lfloor v/64\rfloor$ in the edge bits. The trace is the sum of squares of these entries. The square root of each correction term has degree at most $2d$. Both bounds are at most $hv/16=dv/64$. The [Tseitin functional][pe] is nonnegative on all these squares and takes the right hand side to $-1+\varepsilon<0$. This proves the span bound.

## Simultaneous row certificates for the lift

The [source factorization lemma][factor] supplies row certificates after restricting to a face of the semidefinite cone. We detail the symmetry step because a rank factorization abstractly need not respect the group.

Choose a feasible $Y_0$ of maximal rank. For any feasible $Y$, the kernel of $(Y_0+Y)/2$ is the intersection of their kernels. Maximality implies $\operatorname{range}Y\subseteq D=\operatorname{range}Y_0$. This makes $D$ invariant under all $U_\gamma$, by applying the inclusion to $U_\gamma Y_0 U_\gamma^{\mathsf T}$. Restrict the affine equations to symmetric matrices supported on $D$ and use an orthonormal basis of $D$. The resulting affine slice $\mathcal L_D$ contains a positive definite feasible point. Write $U_\gamma^D$ for the restricted action.

For each row set $x\in\mathcal X$, write $s_x(Y)=\psi(Y)(\delta(x))-1$ on this reduced slice. Binary cut prices make this affine slack nonnegative at every feasible point. There are $D_x\succeq0$ and $\mu_x\ge0$ giving
$$
 s_x(Y)=\operatorname{tr}(D_xY)+\mu_x\qquad(Y\in\mathcal L_D).
$$
Indeed, separate the origin from the open convex set of $(Y-Z,s_x(Y)+t)$ with $Y\in\mathcal L_D$, $Z\succ0$, $t>0$. A nonzero separating functional $(H,\alpha)$ nonnegative on that set has $H\preceq0$ and $\alpha\ge0$ by varying $Z,t$. If $\alpha=0$, using $Y_0$ and letting $Z$ tend to zero forces $H=0$. Thus $D_x=-H/\alpha$ is positive semidefinite, and letting $Z,t$ tend to zero shows the affine difference $s_x(Y)-\operatorname{tr}(D_xY)$ is nonnegative throughout the affine slice, hence constant. All these certificates use the same reduced support. This follows the paper's maximal-rank argument. The [Lean proof][lean] instead reduces using the chosen lifts.

Set $A_x^0=\operatorname{diag}(D_x,\mu_x)$ and $T_\gamma=\operatorname{diag}(U_\gamma^D,1)$. Average
$$
 A_x=\frac1{|\mathcal G|}\sum_{\gamma\in\mathcal G}
        T_\gamma^{\mathsf T} A^0_{\gamma x} T_\gamma .
$$
Every summand pairs with $\operatorname{diag}(Y,1)$ to give $s_x(Y)$ for every feasible $Y$, by equivariance of the projection. The average is positive semidefinite and satisfies $A_{\gamma x}=T_\gamma A_xT_\gamma^{\mathsf T}$ by reindexing. The principal square root $R_x=A_x^{1/2}$ has the same covariance by uniqueness. Thus the span of its entries is invariant and has dimension at most $(\dim D+1)^2\le(r+1)^2$.

For each partial matching price choose any feasible lift $Y_\phi$ within $\delta<1/2$ of its infimum, with a common positive $\delta$. Use $B_\phi=\operatorname{diag}(Y_\phi,1)$. The [binary correction](fourier.md) gives the required identity with $\varepsilon=2\delta$. Applying the span bound proves the order estimate.

## Optional refinement using only even permutations

Suppose the lift has the same orthogonal-conjugation property for $\prod_u\operatorname{Alt}(C_u)$ alone, or the row span is invariant under this smaller group. Then the corresponding dimension bound strengthens to $3^{\lfloor v/64\rfloor+1}$, and in the lift case
$$
 (r+1)^2\ge 3^{\lfloor v/64\rfloor+1}.
$$
The support reduction and averaging above work for this group. The local alternating group is transitive on the slice since any odd permutation sending one subset to another can be made even by swapping two elements inside the target subset. Thus the decomposition into $f_S$ is unchanged, now with even permutations for the averages.

If $f_S\ne0$, then $\dim W\ge 3^{|S|}$. To see this, use double transpositions, each swapping two disjoint pairs. They generate the alternating group when $g\ge5$. Indeed, each 3-cycle is a product of two transpositions sharing one point. Multiply each transposition by the same swap on two unused points to express the cycle as a product of two double transpositions.

For each $u\in S$ in turn, choose a double transposition $\sigma_u$ whose operator $I-\sigma_u$ leaves the current vector nonzero. This is possible because a nonzero vector with zero average in this coordinate cannot be invariant. Previous differences commute with all operations in the next coordinate, so the zero-average property persists. The vector $\prod_{u\in S}(I-\sigma_u) f_S$ is then nonzero and has eigenvalue $-1$ for each $\sigma_u$.

On the same four points pick a second double transposition $\rho_u$. These permutations commute with all previously chosen ones, and $\sigma_u\rho_u$ is the third double transposition there. For each $u$ choose one of the projections $(I+\rho_u)/2$ and $(I-\rho_u)/2$ keeping the vector nonzero. At least one works since they sum to the identity. We now have a simultaneous eigenvector. For the three local double transpositions exactly two eigenvalues are negative, because the first is negative and the third is the product of the first two. A 3-cycle on three of the four points cyclically permutes the three swaps of pairs by conjugation. Applying these cycles independently gives $3^{|S|}$ sign patterns in $W$. The corresponding vectors are independent since the commuting involutions have a direct sum of simultaneous eigenspaces, obtained by the same sign projections.

The degree and pseudo-expectation argument then applies with base three.

This is a written proof. It uses the cited expander and pseudo-expectation results, with a smaller gadget than the one used for the paper's full rank theorem. The unrestricted binary-price problem remains open in this audit.

[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L13-L17
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L51-L59
[gadget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L81-L98
[pe]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L67-L79
[factor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L19-L24
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Formulations/Factorization.lean#L48-L64
