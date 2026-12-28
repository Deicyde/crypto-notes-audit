# Note 139 · Can repeated labels invalidate the passage to many copies?

**Batching can improve mean correlation exponentially over multiplying the best one-copy values.** This happens on [actual inputs of Theorem 7.4][model]. For a list of sixteen four-bit words with exactly one duplicate label pair, the optimum is $17/32$. For two independent such lists it is $1/2$, well above $(17/32)^2$. Both optima are achieved within the gate budgets at $d=w=4$. The theorem only asserts the bound at selected, sufficiently large parameters. This finite example tests the proof step.

[Theorem 20.1][paper] survives. Its proof requires a **lower** bound on the mean correlation of the particular signed sum produced for the batch. A product of fixed signs gives this lower bound even when the new predictor computes jointly on independent lists. We verified the direction and the order of the expectations.

## Where the signs go

Write $A$ for the target sign, $X$ for the input shown to the predictor and $\sigma$ for the hidden switch settings. For bias $e$ let $\epsilon(\sigma)$ be the sign of $\mathbb E_{Y,Z} Ae(X)$ at that setting, choosing either sign at zero. The [paper's weight][weight] is simply

$$
\varphi(x)=\mathbb E[\mathbf 1_{X=x}\,\epsilon(\sigma)A].
$$

This sums all signed contributions from the same input. It is not necessary to recover $\epsilon$ from $X$. For example, choose identical labels throughout one list, and let the output bit be the first bit of $Y_0$ plus the first bits of $Z$ on a fixed half of the positions, modulo two. At fixed permutation $\pi$ the signed correlation is $\pm2^{-w2^w}$, negative exactly when $\pi(0)$ is in that half. Averaging over $Z$ forces $\pi Y$ to equal the bit mask of the chosen half. The labels reveal nothing, and using a sign determined solely by the visible labels would give zero. This example takes just $2^{w-1}$ XOR gates for every allowed $w$.

Lean [chooses signs before batching][signs], retaining the latent settings and arrays in [Lemma 20.2][lemma]. The [switch map][switch] and [array map][arrays] are bijections because each layer stays inside its list. Hence for **any** joint bounded predictor $P$ the weighted sum in the lemma is

$$
\mathbb E_{\sigma_1,\ldots,\sigma_q}
\left[(\prod_i\epsilon(\sigma_i))
\mathbb E_{Y,Z} P(X_1,\ldots,X_q)\prod_i A_i\right]
\ \le\ \mathbb E_{\sigma_1,\ldots,\sigma_q}
\left|\mathbb E_{Y,Z} P(X_1,\ldots,X_q)\prod_i A_i\right|.
$$

[The formal inequality][batch] uses exactly this direction. It [feeds the strict bound for signed predictors][apply] before taking the root. The [one-layer identity][digit] transfers the result to [Theorem 7.4][last]. The proof for the language and for sorting uses [distinct address labels][address].

## Exact experiment with one hidden swap per list

Label the sixteen positions by $0,0,2,3,\ldots,15$ padded to eight bits. More generally use the same pattern for $2^w$ positions. The visible labels determine a reference matching, sending the first tied source to the earlier tied destination. The actual matching differs by a fair bit $b$ independent of the arrays. Let $A_0$ be the reference sign. Then

$$
 A=A_0(-1)^{bD},\qquad
 D=(Y_0+Y_1)\cdot (Z_i+Z_j),\qquad
 p=\Pr[D=0]=(1+2^{-w})/2,
$$

where $i,j$ are the two tied destinations. Both differences are independent uniform words. In one list the optimal mean is $p$. In fact, any choice of two signs for the two hidden settings is, up to a global sign, $(-1)^{ab}$ for some bit $a$. Averaging over $b$ retains only $D=a$. The reference sign attains $p$. The same reasoning bounds every product of separate sign choices by $p^q$, even for a joint predictor.

At $w=4$, take the joint predictor $A_{0,1}A_{0,2}(-1)^{D_1D_2}$. Its signed correlations for hidden bits $00,01,10,11$ are

$$
 (287,\ 257,\ 257,\ -223)/512.
$$

Their average is $(17/32)^2$ and their mean absolute value is $1/2$. Both one-list correlations of the reference predictor are positive, so these are exactly the two sides of [the batch inequality][batch] with its signs. This is optimal. A sign table on two hidden bits is either an affine character up to sign or has all four normalized Walsh coefficients of magnitude $1/2$. In the first case the optimum is at most $p^2$. In the second, averaging over the two bits first leaves a coefficient of magnitude $1/2$ for each $D$. The argument applies conditional on every visible label order. Pairing up any even number $q$ of copies now gives $2^{-q/2}$, an exponential separation from the product bound.

**Gate check.** The [binary gate model][gates] permits all two-bit functions. For each list compute fifteen equality tests on the low four bits at each destination, sharing four negations. A prefix OR distinguishes the first and second zero. These cost $16(4+15\cdot3+3)=832$ gates. Route each reference bit of $Z$ by sixteen ANDs and fifteen ORs, costing $64\cdot31$ gates. The inner product costs 127 and the difference bit costs 15. The single-list reference predictor needs at most 2,943 gates. Two lists including both differences and three final gates take 5,919, below $4^3\cdot2\cdot4\cdot16=8,192$.

## When ambiguity alone gives the printed bound

Choose any $k$ disjoint pairs of equal labels within the individual switches of **one** [layer][layer]. Condition on everything about the switches except the order inside each of those pairs. The hidden bits $b$ are uniform and independent. Array positions before and after this layer are just permuted, so the target changes from its reference value by $(-1)^{b\cdot D}$ with $k$ independent copies of $D$ above.

For a sign table $\epsilon(b)$ write $\widehat\epsilon(a)=\mathbb E_b\epsilon(b)(-1)^{b\cdot a}$. Optimizing over the predictor after fixing the signs gives at most $\mathbb E_D|\widehat\epsilon(D)|$. Cauchy–Schwarz and Parseval bound this by

$$
\left(p^2+(1-p)^2\right)^{k/2}=\left((1+2^{-2w})/2\right)^{k/2}.
$$

For $w\ge2$ and $k\ge3t2^w/d$ this is strictly below the paper's $2^{-t2^w/d}$ since $(17/32)^3<1/4$. This check allows unlimited computation. It does not establish the [stronger formal exponent][formal] or treat the distinct labels in the main reduction.

**Exact value for more lists.** With one tied pair per list, even $k$ lists and $8\le w$ with $k\le w$, the unrestricted optimum is exactly $2^{-k/2}$. Pairing lists attains this by the same two-list calculation. For the upper bound take uniform $a$ in $\{0,1\}^k$ and put $u(a)=2^{k/2}|\widehat\epsilon(a)|-1$. Parseval gives $\mathbb E u=-\mathbb E u^2/2$. Every nonzero $u$ has magnitude at least $2^{1-k/2}$ because a sum of $2^k$ signs is even. The density $\rho(a)=2^k\Pr[D=a]$ satisfies

$$
\max|\rho-1|\le (1+2^{-w})^k-1\le 2w\,2^{-w}\le2^{-k/2},
$$

using the geometric series with ratio $w\,2^{-w}$. Thus $(\rho-1)u\le u^2/2$ pointwise and $\mathbb E\rho(1+u)\le1$. This bound concerns unrestricted predictors. The finite circuit test above separately checks the gate budget at width four.

## Reproduction

Run [batches.py](batches.py) with Python 3.10 or later and compare [the log](batches.log). The script exhausts the actual permutations and arrays at $w=2$, enumerates sign tables through four hidden bits, and checks a binary circuit at every tie location with sampled remaining data at $w=4$. The general arguments and the gate count are by hand. The replay is separate from Lean.

[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L19-L31
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L2-L8
[weight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L59-L66
[signs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Batches.lean#L20-L39
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/ToSignedSum.lean#L49-L58
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Batches.lean#L49-L75
[arrays]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Batches.lean#L77-L99
[batch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Batches.lean#L102-L122
[apply]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum.lean#L60-L90
[digit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/OneDigit.lean#L49-L58
[last]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum.lean#L117-L138
[address]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L33-L45
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L7-L17
[layer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Predictors/Butterfly.lean#L13-L46
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Predictors/Butterfly.lean#L48-L71
