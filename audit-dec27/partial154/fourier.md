# Binary matching prices force many Fourier characters in row square roots

**Even with arbitrarily large free coordinates, the square roots of the odd-cut factors cannot all use a small common set of Fourier characters.** This is a restriction on how a factorization depends on its row. It leaves open the size of a general semidefinite program.

Use the [expander family][graph] from Note 154 with $d=8^8$, $v=2m$ nodes for a perfect square $m$, $h=d/4$ and $v\ge128$. Put $L=(d+4)/2$, $g=d+2L=2(d+2)$ and take even $N\ge gv$. Our argument needs only the [Tseitin functional][pe] and the [gadget definitions][gadget]. It does not use the paper's rank theorem or its much larger lower bound on $L$.

## The finite claim

For each node $u$ let $C_u$ be a gadget of $g$ vertices. A row $x$ assigns bits to these vertices with prescribed parity $\tau(u)$ in each gadget, where the total charge is odd. Padding vertices all have bit zero. A column $\phi$ specifies the ordered $d+2$ named vertices and a pairing of the others at each node. For edge bits $z$ of the expander, the first $d$ named bits are the incident edge bits, the next bit is zero and the last indicates a violated equation at $u$. The two vertices of each decoy pair receive the same independent bit. Call these entries planted. Write $V(z)$ for the number of violated equations.

Let $A_x,B_\phi$ be positive semidefinite matrices of order $a$. Suppose that on every planted entry
$$
  \operatorname{tr}(A_xB_\phi)+C_\phi(x)=V(z)-1+\varepsilon,
  \qquad 0\le\varepsilon<1,
$$
where $C_\phi$ is a sum of nonnegative functions each depending on at most two row bits. The functions and their magnitudes may vary with the column. Nothing is prescribed away from the planted entries.

Choose any real matrix factors $A_x=R_x R_x^{\mathsf T}$ of common width $w$. Expand the entries of $R_x$ in characters $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$. Replacing $S$ by its complement in one gadget changes only a fixed sign, so use one representative per class modulo whole gadgets. Let $D_j$ be the union of the Fourier supports in column $j$ of $R_x$ and $D=\bigcup_j D_j$. Then
$$
 \boxed{\binom{|D|}{2}\ \ge\ \left|\bigcup_j
  \{S\mathbin{\triangle} T:S,T\in D_j,\ S\ne T\}\right|
  \ \ge\ (4/3)^{\lfloor v/64\rfloor+1}.}
$$
In particular, if each entry of the principal square root $A_x^{1/2}$ has at most $s$ frequencies, then $a\binom{as}{2}\ge (4/3)^{\lfloor v/64\rfloor+1}$ by counting the pairs within each of its $a$ columns.

## Why a small support would give a forbidden sum of squares

Let $t=\lfloor v/64\rfloor$. Pick each local gadget independently and uniformly as in the paper. A difference $S\mathbin{\triangle}T$ survives averaging over the decoy bits precisely if it is constant on each decoy pair. In a gadget where the difference is neither empty nor full, fix a vertex on the smaller side. It is a decoy with probability $1/2$. Conditional on this event, its partner is uniform among the other $g-1$ vertices by permutation symmetry. At least $g/2$ of them are on the opposite side. Thus survival has probability at most $3/4$ there.

If the second inequality in the box failed, a union bound would give a column $\phi$ for which every surviving difference used by any $D_j$ is nonconstant in at most $t$ gadgets. Fix this column. Write the trace as the sum of squares of the entries of $B_\phi^{1/2}R_x$. Each entry in column $j$ uses only $D_j$. On the planted entries each character becomes a sign times a character of $z$ times a character of the decoy bits. Group terms by this last character. Averaging each square over the decoys removes cross terms between groups.

Within a group, factor out the $z$ character of any one of its terms. This leaves the square unchanged. Each resulting frequency comes from a surviving difference, hence depends on at most $dt$ edge bits. Whole gadgets contribute only constant signs, since the local parity is fixed. This gives a sum of squares of degree at most $dt$ in each squared function. For a fixed choice of decoy bits, the square root of each individual nonnegative correction depends on at most $2d$ edge bits. Averaging their squares also gives a sum of squares. Both degree bounds are at most $k=hv/16=dv/64$.

The [functional in Note 154][pe] is nonnegative on every such square, sends $1$ to $1$ and sends $V$ to zero. Applied to the planted identity averaged over decoys it would give $0\le-1+\varepsilon$. This proves the bound without any estimate on nonplanted entries.

## Obtaining the identity from binary prices

Let $K$ be one [affine image of a spectrahedron][definition] of order $r$ returning the exact infimum for every binary price vector on the complete graph. Every output $y$ is nonnegative by the singleton tests, and every vertex has weighted degree at least one by the star tests. For column $\phi$ price the decoy pairs, the variable edges joining named copies of each expander edge, and fixed padding pairs at zero. These form a partial matching $P$. Its $2v$ uncovered vertices $U$ are the two remaining named vertices in each gadget. All other edges cost one. The true minimum is $v$ by counting uncovered vertices and then pairing them. Choose any output $y=y_\phi$ spending at most $v+\delta$ for a common $0\le\delta<1/2$. Any positive such tolerance works without attainment.

Identify $x$ with its marked set. Let $D_x$ be its cut and $Q$ the paid edge set, the complement of $P$. Since $x$ has odd cardinality, $y(D_x)-1$ is a valid slack. By [Lemma 5.2][factor] these slacks evaluated at the selected outputs have factors $A_x,B_\phi$ of order at most $r+1$.

Write $E(x)$ for edges with both ends marked and $d_i^Q$ for the weighted degree at vertex $i$ on paid edges. Use the correction
$$
 C_\phi(x)=2y(E(x)\cap Q)
 +\sum_{i\notin x}\big(d_i^Q-\mathbf1_{i\in U}\big)
 +2v+2\delta-2y(Q).
$$
The edge terms are nonnegative. An uncovered vertex has only paid incident edges, so $d_i^Q\ge1$ there. All other degrees are nonnegative. The last term is nonnegative by the spend bound. This adds at most $\binom N2+N+1$ nonnegative products of a column coefficient and an indicator on at most two row bits, including the constant indicator. Counting paid edge ends gives the identity on **all** rows
$$
 y(D_x)-1+C_\phi(x)=|x\cap U|-1+2\delta+y(P\cap D_x).
$$
On planted rows the last term vanishes and $|x\cap U|=V(z)$. Thus the finite claim applies with $\varepsilon=2\delta$. No bound on $y(P)$ was used. The corrected full matrix also has positive semidefinite rank at most $r+2+N+\binom N2$ by direct sums, though the Fourier argument uses the original slack factors.

For every sufficiently large even $N$, take $m=\lfloor\sqrt{N/(2g)}\rfloor^2$. Then $gv\ge N/2$, so the right side of the box is exponential in $N$. If $r=2^{o(N)}$, every factorization of the stated slacks of order at most $r+1$ has some entry of its principal row square root with exponentially many frequencies. Sparse entries of $A_x$ alone do not give the needed sparsity of its square root. A single arbitrary function of the row can have exponentially many Fourier coefficients, so this argument gives no unconditional exponential bound on $r$.

This is a written proof. The result concerns a restricted way to represent row factors and does not change Theorem 1.1.

[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L51-L59
[pe]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L67-L79
[gadget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L81-L98
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L13-L17
[factor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L19-L24
