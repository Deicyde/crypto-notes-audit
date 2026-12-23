# Note 154 — the error threshold when rows are affine

**A stronger conclusion for actual inequality evaluations.** Take even $n\ge6$ and let $\ell$ be the largest odd integer at most $n/2$. Write $c(U,M)=|\delta(U)\cap M|$ for odd sets and perfect matchings of $K_n$. Suppose a nonnegative table $S$ has error at most $\theta$ from $c-1$ at every entry and, for each row, has the form

$$
S(U,M)=a_U+\sum_{e\in M} b_{U,e}.
$$

The coefficients can vary arbitrarily with the row. This is the structure of [affine inequalities evaluated at incidence vectors](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L19-L23). It need not hold for approximate traces with independent errors, or for affine functions evaluated at arbitrary points in a higher-dimensional lift.

Set $\theta_*=(\ell-1)/(\ell+1)$. For some absolute $b>0$, all sufficiently large even $n$, and $0\le\theta<\theta_*$, the following bound holds.

$$
\operatorname{rank}_{\rm psd} S\ \ge\ (1-\theta/\theta_*)\,2^{bn}.
$$

At $\theta=\theta_*$ there is a table of PSD rank at most $\binom n2$. Indeed, take $\theta_*c$. Its error is $|1-2c/(\ell+1)|\le\theta_*$ because $1\le c\le\ell$. Diagonal matrices indexed by edges, one containing the scaled cut indicator and the other the matching indicator, give the factorization.

Thus any fixed error strictly below one preserves exponential rank for affine rows. The endpoint is sharp for this bound. The estimate can be weak when the gap to the endpoint is exponentially small. It does not classify every such sequence. Compare the paper's [uniform shifts](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L26-L39) and [arbitrary perturbations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L169-L171).

## 1. Average the inequalities

On rows of size $\ell$, the simultaneous average over uniform permutations $\pi$ of all vertices satisfies

$$
\mathbb E_\pi S(\pi U,\pi M)=a+b'c(U,M).
$$

To see this, fix the image row $R$. The images of the matching are uniform among matchings with the given crossing count. They contain $(\ell-c)/2$ edges inside $R$, $(n-\ell-c)/2$ inside its complement, and $c$ across. The stabilizer of $R$ permutes each edge type transitively. The expected contribution of each type is its count times the mean of the corresponding row coefficients. Average over $R$ to obtain the claim.

Both $c=1$ and $c=\ell$ occur, by crossing that many vertices and pairing the rest on each side. Hence $a+b'\le\theta$ and $a+\ell b'\ge\ell-1-\theta$, so

$$
a\le -1+\theta\,\frac{\ell+1}{\ell-1}=-\eta,\qquad
\eta=1-\theta/\theta_*.
$$

Averaging the matrices themselves could increase PSD rank. The next two steps avoid that inference.

## 2. Put all the gadget rows on this one orbit

Use the [degree-eight expanders](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Graphs/Expanders.lean#L18-L44) with $d=8$, $h=7/20$, one fixed admissible $L$ and $D=8+2L$. Choose $q=\lfloor\sqrt{n/(4D)}\rfloor$, $v=2q^2$ and $n'=Dv$. For large $n$, $q\ge2$, $n'\le n/2$ and $v\ge n/(8D)$. Embed the [gadget graph](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L41-L47) in the first $n'$ vertices. Complete each gadget matching by a fixed pairing on the remaining vertices. Extend each odd gadget row $U$ by both ends of the first $(\ell-|U|)/2$ padding edges in fixed order. This is feasible because $|U|\le n'-1\le\ell$ and $n-n'\ge\ell$. It preserves every crossing count and is independent of the column.

Now apply a common permutation $\pi$ after padding. For a tuple of gadget keys $\phi$ let $f_{\pi,\phi}(z)$ be the mean entry on rows encoding $z$ in column $\phi$, with this padding and permutation. The [embedding identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L84-L97) and Step 1 imply

$$
\mathbb E_\pi f_{\pi,\phi}(z)=a+b'\operatorname{viol}(z)
\quad\text{for each }\phi,z.
$$

For the [pseudo-expectation $P$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L67-L78) the mean over $\pi,\phi$ of $P f_{\pi,\phi}$ is therefore $a\le-\eta$.

## 3. Use the lifting estimate before the choice of a good column

Here is the needed extension of the written proof. The [formal lifting lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Lifting.lean#L27-L45) asks for negativity for **each** column. Step 2 only gives negativity on average. One cannot invoke that lemma directly.

Rescale a minimum-size factorization of the original table, of order $r$, by the [rescaling lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L115-L122). It is nonzero by the endpoint constraints, and all entries are at most $n$. Thus row traces are at most $r$ and column traces at most $n$. Restrict these same factors separately for each $\pi$. The indexing of the restricted factors has the product structure of the original gadget, since padding each row is independent of the matching and conversely.

By [Steps 1 and 2 of the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L144-L158), for each $\pi$ we have a matrix $W_{\pi,\phi}$ for every $\phi$, satisfying

$$
\mathbb E_\phi\|W_{\pi,\phi}\|_F
\le (\mathbb E_\phi\|W_{\pi,\phi}\|_F^2)^{1/2}
\le 2^{dv}r .
$$

Stop before choosing a favorable $\phi$. For **each** pair $(\pi,\phi)$ the compression in [Steps 3 and 4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L160-L167) represents $f_{\pi,\phi}$, since the left side is the average of the restricted trace products. The low-degree contribution has nonnegative $P$-value by positivity on squares. Each of at most $4^{dv}$ other terms has a subcube indicator of absolute $P$-value at most one, coefficient damping at most $2^{-(3d+2)v}$ and trace factor bounded by $n\|W_{\pi,\phi}\|_F$. Consequently

$$
P f_{\pi,\phi}\ge -4^{dv}2^{-(3d+2)v} n\|W_{\pi,\phi}\|_F.
$$

Averaging this scalar inequality gives $-\eta\ge a\ge-4^{-v}nr$. Thus $r\ge\eta\,4^v/n$, which yields the claimed exponential bound. At no point is a rank bound on the averaged table assumed.

The argument only needs the affine formula for the orbit mean, so rows away from cardinality $\ell$ need no affine structure. The unrestricted perturbation in [the witness calculation](Witness.md) fails this test for nonzero error and $\ell\ge5$, since its signs alternate at crossing counts 1, 3 and 5.

[The exact script](affine154.py) runs with `python3 affine154.py`. It enumerates every row of the selected size and every matching for $n=6,8,10$ using asymmetric row coefficients, checks padding arithmetic, and checks the sharp intercept and endpoint errors [in rational arithmetic](affine154.log). This extension is a written mathematical argument. The finite tests do not machine-verify the lifting inequality.
