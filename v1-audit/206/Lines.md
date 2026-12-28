# Note 206 · The exact error limit in the matching vector application

Does the [very small success probability](Sharp.md) matter for the character code used in [Corollary 1.3][paper]? The [formal decoder claim][claim] allows every error fraction **strictly below** $1/m$. The strict inequality is necessary. We can compute the optimal guarantee for every number of errors on an explicit family, even allowing arbitrary adaptive decoders.

For any $m\ge2$ and $b\ge1$, let $d=2b$, $k=mb$, $n=m^{2b}$ and $H=n/m$. Index the symbols by $(a,i)$ with $a$ one of $b$ blocks and $i\in\mathbb Z_m$. Use the following two vectors per symbol, viewed as $b$ ordered pairs modulo $m$.

| Vector | Block $a$ | Every other block |
|---|---|---|
| $u_{a,i}$ | $(-i,1)$ | $(1,0)$ |
| $u'_{a,i}$ | $(1,i)$ | $(0,0)$ |

Their cross inner products are $j-i$ in the same block and $1$ across blocks. Only the diagonal gives zero, including for composite $m$. For **every** target and every integer $0\le h\le H$, the best success probability guaranteed against up to $h$ errors with $m$ reads is

$$
1-h/H.
$$

This includes the range $k\ge4m$ where the [size proof][size] needs Proposition 4.4. It also includes codes meeting the length theorem's premise, for example $b\ge8m$ at $\rho=1/(2m)$.

## Lower bound

Write $\omega=\exp(2\pi i/m)$ with $i$ in this expression denoting the imaginary unit. The row at position $v$ has entries $\omega^{v\cdot u'_{a,j}}$. For target $(a,i)$ the [lines][lines] in direction $u_{a,i}$ have size exactly $m$ because of the second coordinate of block $a$. Averaging the rows on a line leaves only the target entry, a known phase. Indeed the other entries each sum a full geometric progression with nontrivial ratio, even when that ratio has order less than $m$. Choose one of the $H$ lines uniformly, read it and remove the phase. At most $h$ lines are spoiled. This is the [matching argument][decoder] with the integer count retained.

## Upper bound against adaptive queries

Fix a target $(a,i)$. Set all other message blocks to zero. Write $v_a=(z,t)$ and let $x_j$ be the message in block $a$. Every read now reveals exactly a known phase $\omega^z$ times one of the $m$ numbers

$$
y_t=\sum_{j=0}^{m-1}\omega^{tj}x_j,\qquad
x_i=\frac1m\sum_{t=0}^{m-1}\omega^{-ti}y_t.
$$

The inverse formula follows by the same geometric sum, so the $y_t$ can be chosen freely. Every one is needed because every coefficient of $x_i$ is nonzero. Each class $t$ occupies exactly $H$ positions.

Choose the $y_t$ and one extra value $w$ independently and uniformly from a set of $L$ distinct complex numbers. Independently select $h$ of the $H$ positions of class zero uniformly. At those positions replace $\omega^z y_0$ by $\omega^z w$. This makes at most $h$ errors, including when $w=y_0$.

Fix a random tape. Until the first visit to class zero the replies give no information about the selected positions. Thus the probability that there is a first visit and it is clean is at most $1-h/H$. With only $m$ reads, seeing every original variable requires exactly one visit per class and a clean visit to class zero.

On all paths missing an original variable, condition on the mask and the transcript. A missed variable is still independent and uniform. Changing it leaves every answer and hence every subsequent address unchanged. Even when the decoy happens to equal that variable, seeing the decoy conveys no information about the original. The probability of guessing the requested symbol on such a path is at most $1/L$.

Averaging gives success at most $1-h/H+h/(HL)$. This bound applies to the [formal measurable witnesses][coins] too. There are only finitely many sampled inputs. Average their witness indicators over inputs at each fixed tape, bound the average by the deterministic argument, then integrate over tapes. Let $L$ grow to prove the upper bound. With fewer than $m$ reads the same reasoning gives no positive uniform guarantee even at zero errors.

At $h=H$ the all-zero received word is within range of infinitely many messages obtained by varying only $y_0$. Even unrestricted reading cannot give a positive uniform guarantee there.

## Why neither step of the corollary fails

The [formal proof][size] passes the matchings directly to the length estimate for vectors. It does not invoke a decoder at radius $1/m$. In fact the projection calculation is especially simple here. On a whole line let $G$ be the sum of the orthogonal projections onto the $m$ row lines and $e$ the target. Each row has squared norm $k$ and constant target phase along the line. The averaging identity gives $Ge=(m/k)e$. So $e^*(I+RG)^{-1}e=1/(1+Rm/k)$, and the [paper's half bound][paperR] holds exactly when $R\ge k/m$.

For the [stronger projection construction][leanR] the exact threshold is $2k/m$. Necessity follows by testing $\delta I+RG$ for arbitrarily small positive $\delta$. Sufficiency follows from $RG\ge2ee^*$ and testing this inequality against $M^{-1}e$ for any positive definite $M\ge RG$. These thresholds concern the projection witnesses on whole lines. The existential statement also permits other positive semidefinite matrices.

## Check

Run **python3 -B lines.py** and compare [the log](lines.log). [The script](lines.py) checks all line partitions in four instances and verifies cancellation by counting exponents. For $m=b=2$, $L=2$, it also maximizes success over all 4,096 two-read address trees for the target $(a,0)$ in the first block, optimizing the output separately at every leaf. Known signs are removed from each reply. Shorter trees can ignore replies. The optimum on the finite distribution is exactly $1-h/(2H)$ at each of the nine budgets. The arbitrary-size proof and limit in $L$ are by hand.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/codes.tex#L66-L76
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Statements.lean#L102-L108
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/MatchingVectors.lean#L138-L182
[lines]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/MatchingVectors.lean#L50-L79
[decoder]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L176-L191
[coins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Definitions.lean#L19-L49
[paperR]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/proof.tex#L5-L11
[leanR]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Hypergraph/Targets.lean#L37-L67
