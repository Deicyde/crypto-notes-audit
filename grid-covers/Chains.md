# Note 195 · The trace covers in the actual normal chains

**The numerical bound on the few-solution side does not require regularity.** It applies to every further finite cover of the specific trace cover used in [Proposition 4.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L47-L57). On the actual normal chains we can also sharpen both sides of the limit estimate.

Use the [paper's parameters and groups](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L23). Put $k=d+1=2h+1$, $P_j=H\cap K_j$ and $t_j=[H:P_j]$. Write $L$ for the normalized nullity limit of the original matrix over $\mathbb F_q$ along $N_m$ and $L_j$ for the limit along $N_m\cap K_j$ at fixed $j$. Then for $j\ge2$,
$$
t_j=[G:K_j]/p^2,\qquad
\boxed{\frac{L}{t_j}\le L_j\le\min\left(L,\frac{k^2-1}{t_j}\right).}
$$
The [formal bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L114-L123) are $1/[G:K_j]$ and $q^2/[G:K_j]$. At $p=2,\ h=8$ these go from $1/(4t_j),1024/t_j$ to $L/t_j,\min(L,288/t_j)$ with $L\ge1$. The diagonal sequence with $j=m$ decays on the order of $1/m$ in this setting.

[A degree refinement](Degree.md) gives $L\ge4$ in all settings. [The exact identities](Exact.md) further give $t_jL_j=L$ when $q/p\ge4h$, including $p=2,h=8$. The graph argument here also controls unrestricted refinements and covers every setting.

## 1. Identifying the finite graph

The [trace homomorphism](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L72-L95) replaces the two step sizes by their field traces. Let $D_j=G/K_j$, identified with the image of this homomorphism followed by reduction modulo $z^j$. For $j\ge2$, each element of $D_j$ has a well-defined position in $\mathbb F_p^2$, since $N_j\le N_2=H$. The position of the image of a word at $(a,b)$ is $(\operatorname{Tr}a,\operatorname{Tr}b)$. The trace is onto. The image of $H$ is precisely the position-zero subgroup in $D_j$. Indeed, when both traces vanish, writing the word as $g u_1(a)u_2(b)$ with $g\in H$ gives the same image as $g$. Hence $[G:HK_j]=p^2$ and $t_j=|D_j|/p^2$.

In the trace cover $G/P_j$ the points are exactly the triples
$$
(\xi,a,b)\in D_j\times\mathbb F_q^2,\qquad
\operatorname{position}(\xi)=(\operatorname{Tr}a,\operatorname{Tr}b).
$$
The map recording image and position has kernel $P_j$. It is onto these triples because any representative can be adjusted by horizontal and vertical steps of trace zero to reach the specified coordinates.

Let $V_i$ be the image of $U_i$ in $D_j$. Each has order $p$ and $V_1\cap V_2=1$ by the position map. Construct a bipartite graph with row groups $\xi V_1$, column groups $\xi V_2$, and an edge $\xi$ joining these two groups. This graph is connected since $V_1,V_2$ generate $D_j$. Two groups meet in at most one edge since the intersection of the two subgroups is trivial.

Each row group represents $q/p$ actual rows, one for each $b$ with the prescribed second trace coordinate. A fixed $b$ and the group determine the row since the first coordinate of the position distinguishes the $p$ elements of $\xi V_1$. The columns have the same description with $a$ in place of $b$. For every edge $\xi$ the point triples give **all** crossings between these two groups. Thus the graph of lines in this cover is obtained by replacing the vertices of a connected bipartite graph by groups of $q/p$ vertices, and its edges by complete bipartite blocks.

## 2. The unrestricted bound and the actual limits

The [parameter condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L20-L42) ensures $q/p=h(h/p)\ge 3h\ge k+1$, since $h$ is a power of $p$ greater than $2p$. Start with $k+1$ rows and columns in one block. Insert the rest of its two groups, then traverse the connected graph of groups and insert each new group from a previously present neighbor. Each vertex has at least $k+1$ available neighbors, so [the counting lemma](Covers.md) applies. Every finite $r$-sheet refinement with $c$ components has
$$
\dim S\le(k^2-1)r+c.
$$
It is enough that the graph be a cover. No quotient group for the refinement is needed. As in the ring example equality is attainable by changing one matching among $r$ disjoint copies. Each copy admits the $k^2$ base bivariate polynomials. A permutation with $c$ cycles costs exactly $r-c$ independent conditions on this family. Every edge is in a square, so the changed edge does not disconnect its block on deletion.

Now return to the actual [normal chain terms and their limits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L31-L82). Put $r_{m,j}=[P_j:N_m\cap P_j]$ for $m\ge2$. The refinement is connected. Lifting solutions from $N_m$ and using $[N_m:N_m\cap P_j]\le t_j$ proves the lower bound in
$$
\nu(N_m)\ \le\ t_j\nu(N_m\cap K_j)\ \le\ k^2-1+1/r_{m,j}.
$$
The upper bound follows from the counting lemma. For fixed $j$, $r_{m,j}\ge [H:N_m]/t_j\to\infty$. In addition [monotonicity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L23-L29) gives $\nu(N_m\cap K_j)\le\nu(N_m)$. Passing to the limits proves the boxed statement. At $j=0,1$ every generator becomes the identity modulo $z^j$, so $K_j=G$ and $L_j=L$. At $j=2$, $P_2=H$ as well.

Even on the diagonal, $r_{m,m}\to\infty$. The $2(q-1)^{m-1}$ alternating reduced words of length $m-1$ have distinct matrix representatives of degree at most $m-1$ by the [free-product embedding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L7-L17). They remain distinct modulo $z^m$. On the other hand $D_m$ lies in the group of determinant-one matrices over $\mathbb F_p[z]/(z^m)$ equal to the identity modulo $z$. Its size is at most $p^{3(m-1)}$. At each reduction step from $z^{i+1}$ to $z^i$, $i\ge1$, the kernel consists of matrices $I+z^i A$ with $\operatorname{tr} A=0$. Hence
$$
r_{m,m}\ge\frac{[H:N_m]}{t_m}\ge
\frac{2p^2}{q^2}\left(\frac{q-1}{p^3}\right)^{m-1}.
$$
Here $h\ge p^2$, so $q-1>p^3$. In particular the upper estimate $k^2-1+o(1)$ for the product $t_m\nu(N_m\cap K_m)$ holds for every setting in the paper.

## 3. Exactly which rings occur in characteristic two?

Let $p=2$. The group $D_j$ is generated by the two involutions $u_1(1)$ and $u_2(1)$ modulo $z^j$. Their product is
$$
R=I+z\begin{pmatrix}z&1\\1&0\end{pmatrix}.
$$
The coefficient matrix after factoring out $z$ is invertible at zero. Thus $R^{2^e}-I=(R-I)^{2^e}$ has lowest nonzero degree exactly $2^e$ before reduction. The order of $R$ is $u=2^{\lceil\log_2 j\rceil}$. The two involutions generate a group of order $2u$, since every word is a power of $R$ or a power times the first involution and the involution's position is outside the diagonal. Thus $t_j=u/2$.

The [rectangle generator](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L75-L79) maps to $R^2$ if both traces are one and to the identity otherwise. Consequently $P_j$ is exactly the [ring kernel](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L139-L147) with $A=\operatorname{Tr}^{-1}(1)$, $n=t_j$. The [4,096-sheet example](Covers.md) can be labeled with this very choice of $A$. Its 2,048-sheet ring occurs for every $2049\le j\le4096$.

Since $m/2\le t_m<m$ for $m\ge2$ and $\nu(N_m)\ge1$, the diagonal sequence satisfies
$$
\frac1m<\nu(N_m\cap K_m)\le \frac{2k^2}{m}.
$$
This quantifies the zero limit in the normal chain without relying on the formal statement for nonregular ring refinements. For any sequence of finite covers, regular or otherwise, admitting projections onto trace covers with $t_j\to\infty$, the same counting lemma gives a zero limit with no residual-chain assumption.

## Scope and checks

The bounds use the original matrix over the construction field. The [change of field in the theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125) multiplies the resulting nullities by $[\mathbb F_q:\mathbb F_p]$ when the matrix is expanded in prime-field coordinates. The subsequent scalar extension leaves them unchanged. [Towers.md](Towers.md) treats the different question of which limits become attainable if the maps to the initial graph may be irregular.

Run **python3 -B chains.py** and compare [chains.log](chains.log). [The script](chains.py) checks small trace images, the block graph, the exact ring orders in characteristic two and the order interval of the example. The general group and limit arguments are written proofs, without a replay of the upstream Lean development.
