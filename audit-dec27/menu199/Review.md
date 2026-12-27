# Note 199 · A finite list of choices suffices in Theorem 10.1

**[Finding 23](../../follow-up/Further-review.md#6-three-further-domain-checks) uses a measure of total mass two. Theorem 10.1 requires probability measures.** The [paper][paper] uses countable probability spaces in Theorem 10.1. The [Lean statement][statement] allows arbitrary probability spaces and requires a measurable function. In that setting [the definition][definition] uses the inner probability of being able to reach an output by changing some coordinates. A single exceptional point in a section can change that event.

Here is a stronger consequence of the proof. **One fixed finite list per coordinate suffices at the original success probability and the original size bound on the chosen set.** The lists can be chosen before seeing either the random set or the other coordinates. Even if we also require a quantitative lower bound on the probability of the successful section, the result holds. This extends the [earlier projection check][prior]. It is a deduction from the proof, with no claim of priority.

## Statement

Use the theorem's $0<\beta,\eta\le1$, independent probability factors $X_i$ for $i\in[n]$, and product-measurable $f:\prod_i X_i\to[M]$. Put

$$
s=\left\lceil\frac{24\ln(2M)}{\beta\eta}\right\rceil,\quad
k=\min\{n,\lfloor(40/\beta)^s\rfloor\},\quad
D=M\sum_{j=0}^{k}\binom nj.
$$

Every probability factor is nonempty. Even the empty product is a singleton, so existence of $f$ implies $M\ge1$. Choose any integer

$$
m>8\eta^{-4}\ln(2D),\qquad
\theta=\frac{1}{4\,2^n M m^n}.
$$

There are $b\in[M]$, a set $H$ of at most $k$ coordinates and lists $S_i$ of $m$ entries in $X_i$, with repetitions allowed. Independently draw $x$ from the product and $R$ by including each coordinate independently with probability $\beta$. Write $Q=H\cup R$ and $u=x_{-Q}$. With probability at least $1-\eta+5\eta^2/28$, **both** of the following hold.

1. Some tuple $v\in\prod_{i\in Q}S_i$ gives $f(u,v)=b$.
2. Under fresh independent draws in $Q$, the section has probability $w_{Q,b}(u)=\mu_Q\{v:f(u,v)=b\}>\theta$.

The notation $(u,v)$ puts the coordinates back in their original order. These conditions are measurable by finite union and integration. A measurable choice uses the first successful tuple in index order, with the first tuple as fallback. The finite witness event alone gives a measurable subset of [the original event][definition], hence a lower bound for its inner probability. For $Q=\varnothing$ there is a single empty tuple. For $Q=[n]$ there is a single outside point. This includes $n=0$. For countable discrete factors the lists may be taken from the positive-probability supports. For arbitrary factors the bound concerns the whole section, and a particular listed point may have probability zero.

For fixed $M,\beta,\eta$ a list length $O(1+\ln(n+1))$ suffices since $k$ is bounded independently of $n$. This gives no efficient search algorithm. The number of tuples to try can be exponential.

## Where the extra probability comes from

On a finite uniform grid use exactly the witnesses in [the finite proof][finite]. Write $Z$ for its earliness variable, $V$ for its variance, $E_2=\mathbb E Z^2$ and $K=\ln(2M)/(\beta/2)$. The variable is computed after fixing the selected messages on H. The [clock calculation][clock] has the required independent random set law. [The moment bounds][moments] and the definition of $s$ give

$$
\mathbb E Z\ge1/M,\quad E_2\ge1/M,\quad
4V/E_2\le 12K/s\le\eta.
$$

Grid failure implies $Z\le1/(2M)\le\mathbb E Z/2$. Retain the denominator in [the source's Cantelli step][cantelli]. For grid failure probability $p$ this gives

$$
p\le\frac{4V}{4V+(\mathbb E Z)^2}
=\frac{4V}{E_2+3V}
\le\frac{\eta}{1+3\eta/4}
\le\eta-3\eta^2/7.
$$

The last step uses $\eta\le1$. This argument leaves $s$ unchanged, including when the expression inside the ceiling is already an integer.

## Transfer from a random grid

Draw all $nm$ list entries independently from their respective factors. The grid function $g$ evaluates $f$ at the entries selected by a tuple of indices. Each grid point has the product law. For fixed $Q,b$, the probability at one grid point that $f=b$ but $w_{Q,b}\le\theta$ is at most $\theta$, by integrating over the outside coordinates. The union over $m^n$ points, $2^n$ sets and $M$ values costs at most $1/4$. Outside that union any witness on the grid passes the section test. This quantifies the source's [positive-section argument][grid].

For fixed $Q,b$, freeze the lists inside $Q$. Let $W_{Q,b}$ be the true outside probability of the two conditions above and $\widehat W_{Q,b}$ their average over all outside grid indices. Write $A_{Q,b}=\widehat W_{Q,b}-W_{Q,b}$. For $t>0$,

$$
\mathbb E\exp(t A_{Q,b})\le\exp(t^2/(8m)).
$$

Indeed, with at least one outside coordinate, average the indicator along the $m$ tuples $a+j\mathbf{1}$ modulo $m$ for each starting tuple $a$. Each such diagonal uses independent entries at every step. Its indicators are independent Bernoulli variables with mean $W_{Q,b}$. The log moment generating function of a centered Bernoulli has value and derivative zero at zero, and second derivative at most $1/4$ since that derivative is a Bernoulli variance. Thus each centered diagonal average obeys the displayed bound. Averaging over $a$ gives exactly the grid average. Convexity of the exponential gives the same bound without any independence between diagonals. With no outside coordinates the error is zero. Finally integrate over the frozen lists.

For fixed $H,b$, convexity again gives this bound for $\mathbb E_R A_{H\cup R,b}$, where the expectation over $R$ keeps the lists fixed. Taking $t=4m\varepsilon$ in the exponential Markov bound gives

$$
\Pr_{\rm lists}\{\mathbb E_R A_{H\cup R,b}>\varepsilon\}
\le e^{-2m\varepsilon^2}.
$$

With $\varepsilon=\eta^2/4$ the union over the $D$ eligible pairs costs less than $1/2$. Together with the first union this leaves positive probability of a grid satisfying both requirements. On such a grid apply the finite theorem and the improved estimate above. For its chosen pair the empirical success of reaching $b$ is bounded by the average of $\widehat W$ since every grid witness passes the section test. Consequently the true failure probability is at most $p+\varepsilon\le\eta-5\eta^2/28$, as asserted.

## Dependence on null sets

The same $H,b$ can work across all product-measurable versions equal almost everywhere, with the lists allowed to depend on the version. There are finitely many pairs, so one pair works on a positive-probability set of lists. For each fixed alternative version, Fubini gives the same section probabilities almost everywhere. It also gives equal values for almost every outside point and almost every random list at each fixed tuple of inside indices. Intersect these finitely many full-measure conditions over tuples and sets $Q$. Some lists in the positive-probability set still work.

A single finite list need not work for **every** version at once. With one uniform interval, $\beta=1$, $M=2$, $\eta=1/2$ and a constant function, change the function to the other value on the finitely many listed points. The original output then has no listed witness. The paper's Theorem 10.1 concerns countable factors. This example uses the larger formal domain.

## Use in the main theorem

The [first-round reduction][round] enumerates the support of each player's message distribution. Every index refers to a message with positive probability, including indices that represent the same message. The [application of Theorem 10.1][apply] uses this discrete product with both parameters equal to 1/N. It then fixes a suitable random subset and adds it to H. This step needs only the original success probability. The lists above can be mapped through the same support enumerations, so no impossible message is needed in this step of [Theorem 1.3][main]. This comparison gives no efficiency guarantee for a strategy over multiple rounds.

## Check and limits

[Slack.lean](Slack.lean) checks the Cantelli comparison, the saved error and the final error after transfer as denominator-free inequalities over a linearly ordered commutative ring. It takes the probability inequalities as hypotheses. The grid argument and its connection to the original proof are written mathematics. No upstream modules were rebuilt. [Axiom reports](Slack.log) are from Lean 4.34.1 with Std.

Run `sh replay.sh` here with elan and Python 3.10 or newer. The [runner](replay.sh) compares the three axiom reports and an [independent grid calculation](grid.py) with [its log](grid.log). For all 278 binary events on zero through three outside coordinates, it checks every two-entry grid with independent Bernoulli(1/4) samples. The diagonal laws and the averaging identity are exact. The finite convexity check uses a single exponential scale. It does not establish the general tail bound.

[prior]: ../../v1-audit/199/README.md
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/tex/rounds.tex#L13-L17
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Statements.lean#L66-L73
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Definitions.lean#L25-L45
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/ManyValues.lean#L129-L179
[clock]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/ManyValues.lean#L86-L110
[moments]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/ManyValues.lean#L58-L82
[cantelli]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/ManyValues.lean#L32-L40
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/LongMessages/Grid.lean#L59-L80
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Rounds/FirstRound.lean#L22-L31
[apply]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Rounds/FirstRound.lean#L72-L89
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000199-ajtai-linial-optimal/lean/CoinFlipping/Statements.lean#L77-L88
