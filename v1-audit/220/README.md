# Note 220 · Can correlated hidden coins break the entropy inequality?

**Verdict on #72.** The [finite mismatch](https://github.com/Deicyde/crypto-notes-audit/blob/5d4e4099127d0d167eff88c5698666606258de30/note-220/README.md#L3-L23) is real. With one bit and two spares the coins disagree one time in three. That is already the **largest possible** disagreement for those parameters in the unfiltered example with mirrored copies, even with correlated records elsewhere in the input. I found no failure of [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L20-L36). The theorem only requires entropy estimates.

## What the proof actually needs

[Lean quantifies over every mixed state](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Statements.lean#L15-L32) of [six, six, eight and eight systems](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L63-L91). It imposes no independence between systems or blocks within a system. The separate independence claim concerns a [table satisfying the basic inequalities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L49-L77) with zero penalty and Zhang–Yeung expression $-1$. See also the [earlier check of the state space and cone](https://github.com/Deicyde/crypto-notes-audit/blob/5d4e4099127d0d167eff88c5698666606258de30/note-220/Entropy.md#L13-L18).

Two halves can have exactly the prescribed marginals while their coupling forces disagreement or makes normalization impossible. Couple their fair coins to disagree with probability $\alpha$, keeping both strings independent and uniform. With $D=2^m$ and $t$ spare pairs, [the example's weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L58) give posterior disagreement

$$
\frac{\alpha D^{-t}}{(1-\alpha)/D+\alpha D^{-t}}.
$$

Opposite coins force disagreement. Allow correlated strings too and the same coin with complementary strings gives **zero** normalizing mass for $m,t\ge1$. Both halves still have the right marginal law.

This coupling cannot be supplied to [`glue`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Gluing.lean#L30-L39). It takes one amplitude matrix $\Psi$ and forms $\Psi\Psi^\dagger$ on the retained indices, with a fixed Bell factor. The proof [purifies the whole input](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L171-L193) and constructs [its tensor powers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Repetition.lean#L18-L19) itself. Any correlations already in the input remain inside each repetition.

After filtering, [a norm bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L150-L179) justifies [normalization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L232-L259). The [two independence estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L53-L60) bound $S(R)$ above and $S(abR)$ below, where $R$ consists of the mirror and used-up first-side systems. [Subtracting and changing conditioning](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L101-L124) gives a lower bound on conditional entropy. Neither coin agreement nor state closeness enters. The [paper says this explicitly](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/sample.tex#L39-L50) and [excludes the example from the formal dependencies](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/README.md#L43-L51).

Finally [weak monotonicity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L28-L45) gives $\Delta\ge0$ and bounds each directed conditional entropy within a family from above by $\Delta$, even when some are negative. [The second sample](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L195-L213) with error $388\Delta+s/92$ for every $s>0$ yields [the scalar inequality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L30-L68) $\mathrm{ZY}+35{,}696\Delta+s\ge0$. Only $s$ must go to zero. This covers $\Delta=0$ and implies the advertised coefficient $100{,}000$.

## Sharp check for correlations inside the example

In the [unfiltered example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L9-L13), keep orthogonal purifying records of coin and string $i=(b,x)$. Let $A_i$ be the conditional density matrix on **all other glued registers**, multiplied by the probability of $i$. It may depend arbitrarily on $i$. For $t\ge1$, the $t$ target spares carry the same pure basis vector $u_i$ in each slot. The squared weight of records $i,j$ in the mirror is

$$
|\langle u_i,u_j\rangle|^{2t}\operatorname{tr}(A_i A_j).
$$

Indeed, split the retained rows of $\Psi$ by record. The squared Frobenius norm of the $i,j$ block of $\Psi\Psi^\dagger$ is the trace product of the two corresponding glued marginals. Same-basis distinct strings contribute zero. Write $M=\sum_i\|A_i\|_F^2$ for the equal-record mass. By Cauchy–Schwarz the different-basis mass satisfies

$$
2D^{-t}\left\langle\sum_x A_{0,x},\sum_y A_{1,y}\right\rangle_F
\le D^{-t}\sum_b\left\|\sum_x A_{b,x}\right\|_F^2
\le D^{1-t}M.
$$

Thus disagreement is at most $1/(1+D^{t-1})$. Independent uniform records and constant conditional density attain it. For several such blocks, condition successively on earlier matches. Place the remaining subnormalized matrices in a direct sum indexed by earlier records, so cross terms between unequal earlier records vanish. The same bound applies at each step. For $k$ one-bit blocks with two spares, the sharp lower bound on complete agreement is $(2/3)^k$. For example, two independent blocks give $4/9$. Sharing one fair coin across the two blocks while keeping their strings independent raises this to $4/5$, since the same-basis contribution is $1/4$ and the cross-basis contribution $1/16$ before their common factor of $1/2$. These probabilities concern the purifying records.

## Direct check of the theorem on these states

Here is a separate entropy argument that bypasses gluing altogether. In families $C,D$ let each member carry the same product of hidden-coin vectors conditional on classical records $Z_C,Z_D$. Each block uses two mutually unbiased bases in dimension $d\ge2$. Allow any joint law of all coins and strings across blocks and families. Given $Z=(Z_C,Z_D)$, the entire $A,B$ families may be in any joint mixed state, including entangled states. Capitals below denote the originals.

Adjoin $E$ independently given $Z$, using the conditional marginal of $A$. This defines an ensemble with $ECD$ distributed as $ACD$. By the [five-system identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Tables.lean#L75-L90), strong subadditivity and the chain rule,

$$
-\mathrm{ZY}/3\le I(AB;E\mid CD)\le I(AB;ZE\mid CD)
=I(AB;Z\mid CD)\le H(Z\mid CD)
\le H(Z_C\mid C)+H(Z_D\mid D).
$$

The equality uses conditional product structure. Conditional entropy of a classical register is nonnegative by weak monotonicity with a duplicate register.

**Why a spare suffices.** In one block let $X$ be the record, $Q$ its pure vector and $R$ arbitrary quantum side information conditional on $X$. For $j=1,2$ put $L_j=H(X\mid RQ^{\otimes j})$, using identical conditional preparations. Then $L_2\le L_1/d$.

To see this, diagonalize each subnormalized conditional state on $R$. Tensor its eigenvectors, weighted by square roots of eigenvalues, with the $j$ vectors for that record. Their Gram matrix $G_j$ has the spectrum of $RQ^{\otimes j}$ up to zeroes. Its diagonal $P$ contains the spectrum of $XR$, so $L_j=S(P)-S(G_j)$. Grouping by basis, the two diagonal blocks are diagonal by orthogonality. For $t>0$, scale $G_j+tI$ on both sides by $(P+tI)^{-1/2}$. The result has identity diagonal blocks and off-diagonal blocks $B_j,B_j^\dagger$.

$B_2=T(B_1)$ multiplies entries by the cross-basis overlaps. This scales Frobenius norm by $d^{-1/2}$ and contracts operator norm since $T(M)=U^\dagger(M\otimes I)V$ for isometries attaching the respective unit vectors to each index. Schatten interpolation gives $\|T(M)\|_{2r}^{2r}\le d^{-1}\|M\|_{2r}^{2r}$ for $r\ge1$. Explicitly, for $p=2r$ and dual $p'$, take unit Schatten $p,p'$ matrices $M,Y$ of compatible shapes. In $\operatorname{tr}(Y T(M))$ raise positive singular values of $Y,M$ to $p'(1-z/2),pz/2$ respectively, keeping singular vectors fixed. The strip boundary bounds are $1,d^{-1/2}$ by trace/operator and Frobenius duality. Three-lines at $z=2/p$ gives the claim.

By the Schur complement, with singular values of $B_j$ strictly below one,

$$
\ln\det(P+tI)-\ln\det(G_j+tI)
=-\ln\det(I-B_j^\dagger B_j)
=\sum_{r\ge1}\|B_j\|_{2r}^{2r}/r.
$$

Integrating over $0<t<\infty$ gives $L_j\ln 2$ by the primitive $x\ln x-x$ and equal traces. This proves the bound, including singular states.

For a family $V=C,D$ with spare $V'$, expand $H(Z_V\mid VV')$ by the chain rule. In each term drop all spare blocks except the current one, increasing the entropy. Apply the one-block bound with the earlier records and all other original blocks as $R$. Summing gives $H(Z_V\mid VV')\le H(Z_V\mid V)/2$. Their difference equals $r_V=S(VV')-S(V)$ by conditional purity. Each of $C,D$ contributes $8\cdot7$ identical directed terms and the $A,B$ family sums are nonnegative. Therefore

$$
-\mathrm{ZY}\le6(r_C+r_D)\le(3/28)\Delta.
$$

**Limits.** This last coefficient applies only to the recorded product preparations above. General coherent inputs and the filtered auxiliary states need the separate proof described first. This is a source review and a mathematical calculation, without a new Lean build. [Run `python3 check.py`](check.py) with NumPy for [the output](check.log). The script sums the coupling examples exactly and numerically tests mirror weights, entropy contraction and the five-system bounds. Finite tests do not establish the universal inequalities.
