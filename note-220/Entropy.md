# Note 220 · The 28-system bound survives, with a smaller penalty

**Verdict.** The formal statement covers arbitrary finite-dimensional mixed states of the 28 systems. The independence and closure arguments check out. I found no counterexample to [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L28-L34).

There is a quantitative improvement under the original hypotheses. Using an intermediate result from the proof, I obtain

$$
\boxed{\ \mathrm{ZY}(a_1,b_1,c_1,d_1)+\frac{20201}{30}\,\Delta\ge0\ }.
$$

Thus **674 suffices in place of 100,000**. The [separate error calculation](Losses.md) below that threshold gives $1111/2$. The same independence witness works. This says nothing about whether the coefficient could be zero, which would settle the [four-system question](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L50). The improvement below is a separate mathematical argument. It has not been formalized end to end in Lean.

## What the formal result covers

* **State space.** [State](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L16-L26) assigns each system its own natural dimension and takes a complex density matrix on the product basis. The [shared definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Mixed.lean#L13-L27) imposes positivity and trace one. A zero local dimension would leave an empty product basis and trace zero, so that edge case supplies no states. [Marginal tests and the spectral formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Sanity.lean#L17-L34) verify the usual partial trace and von Neumann entropy, including zero eigenvalues.
* **No classical or commutation assumption.** [The main quantifier](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Statements.lean#L15-L32) contains no restriction on the input beyond being a state. Diagonality belongs to a [separate implication](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Statements.lean#L75-L92). The paper's [disjoint example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L86-L90) uses commuting projectors. The economical construction also uses nested sets. [Lean applies larger projectors first](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Typical.lean#L58-L91), as in [Section 7.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L96-L98). Nested projectors need not commute.
* **Independence.** The [Vámos table proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L49-L77) assigns a value to a set through its distinct labels. Even disjoint system sets can have overlapping label images. The certificate below checks all $16^3$ triples of label subsets, allowing overlap. It gives $\mathrm{ZY}=-1$ and all [172 directed penalty terms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L63-L91) zero. This is a table satisfying the basic inequalities. It cannot be a quantum entropy vector.
* **Closure.** The [cone](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L93-L99) closes the range over all finite dimensions. [The separating form](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Cones.lean#L27-L60) is continuous in finitely many real entropy coordinates. The proof handles extra systems by restriction and extends the separating table by a left inverse. No interchange of dimension limits with a measurement is needed.

The [upstream comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/README.md#L43-L49) already records the difference between $92\cdot708$ in the paper and $92\cdot388$ in Lean. The two changes below go beyond that rounding.

## 1. Combine the last two terms before replacing systems

Write $h$ for the entropy table of the originals and $\epsilon$ for the maximum directed within-family conditional entropy. It is nonnegative by weak monotonicity. For any $\lambda>388\epsilon$, use the [28-system layout](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L14-L28) in the [construction up to the glued state](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L195-L213). Stop at line 208, before discarding auxiliary systems. Divide all entropies by the positive repetition count $N$. The factor is $4(16\cdot4+33)=388$.

Use $a,b,c,d$ for the first originals in that state and $e,f,g,h'$ for their mirror images. Write $S$ for the normalized entropy table. The following consequences of [ThreeProperties](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L53-L60) suffice.

1. On each side the entropy of every [listed subset](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L14-L16) differs from its value in $h$ by at most $\lambda$. The list omits $cd$.
2. $S(cg)\le h(c)+\lambda$ and $S(dh')\le h(d)+\lambda$. Each of $c,d,g,h'$ also has a same-side spare outside the eight, given which its conditional entropy is at most $2\lambda$, by [the copies estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L61-L84). Thus for any of these four systems $u$, conditioning on all seven others gives $S(u\mid\mathrm{others})\ge-2\lambda$ by weak monotonicity. Conditioning on fewer gives the same lower bound.
3. $S(ab\mid efgh')\ge h(abcd)-h(cd)-2\lambda$. Indeed the set $R$ of the entire mirror side and the glued first-side systems contains $efgh'$ and misses $ab$. The [two independence estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L232-L259) give $S(abR)\ge h(abcd)-\lambda$ and $S(R)\le h(cd)+\lambda$. Drop conditioning by strong subadditivity.

Consider the [five-system inequality after collecting terms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Tables.lean#L93-L99). Its last two terms combine exactly into $-3S(abcde)$. Put

$$
F(S)=S(ac)+S(ad)+S(bc)+S(bd)+3S(abcd)-2S(c)-2S(d)-S(ab)-S(acd)-S(bcd).
$$

Then $0\le F(S)+2S(ec)+2S(ed)-S(e)-3S(abcde)$.

For $(x,y)=(c,g)$ or $(d,h')$ and $T$ disjoint from both, define

$$
D(T)=S(xT)-S(yT)=S(x\mid yT)-S(y\mid xT).
$$

For $T\subseteq U$ within the eight and avoiding both $x,y$, the following bound saves the repeated replacement cost.

$$
2D(T)-3D(U)\le12\lambda.
$$

Indeed both conditional entropies in the difference lie between $-2\lambda$ and $2\lambda$ by points 1 and 2 and strong subadditivity. Write them as $p(T)$ and $q(T)$ in the displayed order. Since $q(T)\ge q(U)$, the expression is at most $2p(T)-3p(U)+q(U)\le12\lambda$.

Apply this twice, first with $(T,U)=(e,abde)$ for $c,g$, then with $(T,U)=(e,abeg)$ for $d,h'$. This replaces $2S(ec)+2S(ed)-3S(abcde)$ by $2S(eg)+2S(eh')-3S(abegh')$ at cost at most $24\lambda$. Next use point 3 to lower-bound $S(ab\mid egh')$ at cost $6\lambda$ after multiplication by three.

The $F$ terms cost $14\lambda$. Replacing $2S(eg)+2S(eh')-S(e)-3S(egh')$ by the corresponding mirror values in $h$ costs $8\lambda$. The resulting expression is precisely

$$
F(h)+2h(ac)+2h(ad)-h(a)-3h(acd)-3[h(abcd)-h(cd)]=\mathrm{ZY}(h).
$$

Consequently $0\le\mathrm{ZY}(h)+(24+6+14+8)\lambda$. Taking the scalar limit $\lambda\downarrow388\epsilon$ gives

$$
0\le\mathrm{ZY}(h)+20176\epsilon .
$$

No limiting state is required.

**How tight is 52?** For the relaxation consisting of the eight-system basic inequalities, a basic table $h$, and the three numbered bounds above restricted to those eight systems, the multiplier 52 is exact. [The integer tables](tables.txt) have $\lambda=4$ and $\mathrm{ZY}(h)=-208$. Point 2 in this relaxation retains the two joint bounds and the four lower bounds given all seven others. The witness even has side symmetry. These tables certify a limit of this particular argument. They have no asserted realization by density matrices or by the full gluing construction.

## 2. Average the labels while controlling the change of originals

Write $\Delta_v$ for the directed penalty in family $v$ of size $n_v$, so $\Delta=\sum_v\Delta_v$. Every row of directed conditional entropies sums to a nonnegative number by weak monotonicity, since any two distinct entries in a row sum to a nonnegative number.

Take the tensor product of independently relabelled copies of the state, once for each combination of permutations within the four families. Bundle the factors with the same position together. This is a valid finite-dimensional state even when the original local dimensions differ, by [relabeling](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Systems/Entropy.lean#L72-L73) and [systemwise tensor addition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Pippenger/ConvexCone.lean#L20-L41). Divide the resulting bound by the number of factors. The normalized table is exactly the permutation average. Every directed term in family $v$ now equals $\Delta_v/[n_v(n_v-1)]$. Thus the maximum term is at most $\Delta/30$.

There is a cost because the four originals are now uniformly random family representatives. Fix all other representatives, and replace position $i$ in one family of size $n$ by uniform $j$. Write $H_{ij}=S(i\mid j)$ for this input state and $c_R$ for the coefficient in ZY of the entropy of the selected representative together with the subset $R$ of the other three representatives. The coefficients sum to zero for each family.

A downset contains every subset of each of its members. Summing the $c_R$ over each of the 20 downsets of three labels gives the following extrema, also checked in [the verifier](verify.py).

| Family | Minimum $-m$ | Maximum $M$ | $M/n$ |
|---|---:|---:|---:|
| a | −2 | 5 | 5/6 |
| b | −1 | 2 | 1/3 |
| c | −2 | 5 | 5/8 |
| d | −2 | 5 | 5/8 |

For any nonincreasing function of $R$ with range of width $w$, its weighted sum against $c_R$ lies between $-mw$ and $Mw$. Subtract its minimum and decompose the remainder into indicators of upper level sets, all downsets, with total coefficient $w$.

For $j\ne i$ choose $k$ distinct from both in the same family. The change $S(jR)-S(iR)$ equals $S(j\mid iR)-S(i\mid jR)$. Each term is nonincreasing under inclusion of $R$. The first lies between $-H_{jk}$ and $H_{ji}$ by weak monotonicity and strong subadditivity, and the second between $-H_{ik}$ and $H_{ij}$. So the increase in ZY is at most

$$
M(H_{ji}+H_{jk})+m(H_{ij}+H_{ik}).
$$

Average over $j$ including the unchanged case $j=i$, and for each changed case average uniformly over eligible $k$. Write $A=\sum_{j\ne i}H_{ij}$, $B=\sum_{j\ne i}H_{ji}$ and $T=\sum_{j,k\ne i,\ j\ne k}H_{jk}$. The mean increase is at most

$$
\frac{M(B+T/(n-2))+2mA}{n}
\le \frac{M(A+B+T)}n=\frac{M\Delta_v}n .
$$

Here $A,T\ge0$ by the row argument, and $2m\le M$. No sign assumption on $B$ is needed. Apply this successively to the four families. The total increase is at most $5\Delta/6$. Combining with Step 1 gives the claimed coefficient $20176/30+5/6=20201/30$.

The averaging loss itself can attain $5\Delta/6$ on actual classical states. Let $c,d$ be independent fair bits and $b=c\mathbin{\mathrm{XOR}} d$. Repeat each value through its family. Let $a_1$ be constant and its five spares copies of $b$. Then $\Delta=5$ and ZY changes from 1 to 6 whenever a spare replaces $a_1$. Its mean increase is $25/6$. This establishes sharpness of the averaging loss alone.

## Additional checks

### The sharp within-family bound

There is a simpler independent strengthening of [Lemma 7.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L28-L45). In a family of size $n\ge5$,

$$
\Delta_v\ge(n-1)H_{ij}\quad(i\ne j).
$$

For any $k$ outside $i,j$ choose $\ell$ outside $i,j,k$. The chain rule, strong subadditivity and weak monotonicity give

$$
H_{ij}=S(i\mid jk)+S(k\mid j)-S(k\mid ij)\le H_{ik}+H_{kj}+H_{k\ell}.
$$

Sum over the $n-2$ choices of $k$ and add $H_{ij}$ on both sides. The right side takes the full row of $i$ and two entries in each row of $k$. What remains of each such row has $n-3\ge2$ entries with nonnegative sum. Row $j$ also has nonnegative sum. Equality occurs for an isolated fair bit at $i$ with all other systems pure.

At $n=4$ the sharp factor is 2. Take half the preceding sum over the two choices of $k$, then add $H_{ij}$. The unused part of row $i$ is half the sum of two entries. In each row of $k$ the remainder is $(H_{ki}+H_{kj})/2+(H_{ki}+H_{k\ell})/2$. All are nonnegative. A Bell pair and two pure systems give total 2 with maximum term 1. With three systems the Bell pair plus a pure system gives total zero with maximum term 1. This matches where the upstream four-member hypothesis matters.

### The hidden coin can be inferred only approximately

[The informal example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L9-L13) says several systems together let one find the discarded coin. If this means exact recovery, it fails for every finite number of systems. The [Lean overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/README.md#L49-L51) explicitly excludes this example from the formal proof.

Let $d=2^m$ for $m\ge1$ and measure $k\ge1$ systems. The two equally likely states are the rank-$d$ projectors onto the two repeated basis families, each divided by $d$. Their overlap matrix is $d^{-k/2}((-1)^{k x\cdot y})_{x,y}$. For even $k$ the only nonzero singular value is $d^{1-k/2}$. For odd $k$ all $d$ singular values equal $d^{(1-k)/2}$ by orthogonality of the Walsh rows.

If the singular values are $s_i$, choose corresponding orthonormal bases for the two subspaces. Distinct matched pairs span orthogonal blocks. In a block the difference of the two projectors has nonzero eigenvalues $\pm\sqrt{1-s_i^2}$ when $s_i<1$, and is zero for identical vectors. For a binary decision operator $0\le E\le I$, success is $1/2+\operatorname{tr}(E(P-Q))/(2d)$, maximized by projecting onto the positive eigenspace. Thus minimum error is

$$
\begin{cases}
(1-\sqrt{1-d^{2-k}})/(2d),& k\text{ even},\\
(1-\sqrt{1-d^{1-k}})/2,& k\text{ odd}.
\end{cases}
$$

For one-bit strings and two systems it is $1/4$. With three systems it is $(2-\sqrt3)/4$. The probability tends to zero with more systems, consistent with an approximate reading.

## Reproduction

Run `python3 -B verify.py` with Python 3.10 or newer. The [script](verify.py) uses only the standard library. The first line of [the integer certificate](tables.txt) lists $h$ in ascending subset-mask order, with $a$ the low bit. The remaining 256 entries give $S$ in the same order for $a,b,c,d,e,f,g,h'$. The [output](verify.log) checks all 65,536 disjoint triples of eight systems, the marginal and conditioning bounds, the 20 downsets per family, the finite arithmetic and example identities. The certificate was found by linear programming and verified independently with integers. The audit checks the cited source and supplies the deductions above. It does not rebuild the upstream Lean project.
