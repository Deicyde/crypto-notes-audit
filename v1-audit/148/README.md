# Note 148 · Does the circuit proof depend on inputs outside the promise?

**Verdict.** [Finding 66][prior] stands as a scope issue in the [overview][overview]. Both the [paper][intro] and [Lean][defs] fix $N=2^k$ entries per list. On that domain I found no loss of the circuit lower bound. In fact, the two distributions used in the proof can be restricted to promised inputs with exponentially small cost. This supplies an independent route to the bound, even for random mixtures of circuits.

## What upstream needs

With $H$ the normalized Walsh matrix, set $F=x^\top H y/N$, $Y=\{F\ge3/5\}$ and $B=\{|F|\le1/100\}$. The [random polynomial][defs] must return exactly one on $Y$ and zero on $B$, each with probability at least $2/3$ at each input. It has no obligation elsewhere. The [two test distributions][law], rounded Gaussian $\mu$ and uniform $U$, can both leave the promise.

The [formal proof][extract] handles the worst possible behavior there. After [100 trials][amplify], the lower bound for the acceptance gap of a nonzero test is

$$
0.99/20 - 0.01 - 10^4/N.
$$

This clears $0.03$ at $k=21$ and misses at $k=20$. Lean requires $k\ge21$. The [degree-to-size step][size] uses that range, and the [oracle diagonalization][diag] uses the eventual bound on [tables of exactly this shape][tables]. No other list length is needed.

## Independent check using only promised inputs

Write $\mu_Y=\mu(\cdot\mid Y)$ and $U_B=U(\cdot\mid B)$. I obtain, for every test $0\le f\le1$ and $k\ge21$,

$$
\left|(\mathbb E_{\mu_Y}-\mathbb E_{U_B})f-(\mathbb E_\mu-\mathbb E_U)f\right|
\le R_N=e^{-N/1290000}+2e^{-N/20000}<1/5.
$$

Conditioning changes each expectation by at most the discarded mass. Here is a derivation of both tail bounds.

* Under $U$, fix $y$. The linear form in $x$ has squared coefficient norm $1/N$ by [orthogonality][orth]. A centered sign term with coefficient $c$ has moment generating function at most $\exp(\lambda^2 c^2/2)$ because the second derivative of its log is a tilted variance at most $c^2$. Multiplying and optimizing the exponential bound on both tails gives $U(B^c)\le2e^{-N/20000}$.
* Under the [actual rounding rule][round], condition on the standard Gaussian $Z$. The signs are independent with means $a=\theta(Z)$ and $b=\theta(HZ)$. Write $g(Z)=a^\top H b/N$. Split $F-g$ into $(x-a)^\top H y/N$ and $a^\top H(y-b)/N$. Bound the first conditionally on $Z,y$, then the second given $Z$. Each squared coefficient norm is at most $1/N$. This gives a conditional moment bound $\exp(\lambda^2(2/N)/2)$ for either sign of $F-g$.
* Since [the derivative is bounded by eight][theta], $\|\nabla g\|\le16/\sqrt N=L$. For completeness take $q=-g$ and interpolate two standard Gaussian vectors $V,W$ from independence to equality, with cross-covariance $tI$. The [paper's interpolation formula][interp] applied to $e^{\lambda q(V)}q(W)$ gives derivative
  $\lambda\mathbb E[e^{\lambda q(V)}\langle\nabla q(V),\nabla q(W)\rangle]$.
  The required functions and their first two derivatives are bounded for each fixed $\lambda$. Integrating from zero to one and dividing by $\mathbb E e^{\lambda q}$ yields
  $(\log\mathbb E e^{\lambda(q-\mathbb E q)})'\le\lambda L^2$ for $\lambda\ge0$, now differentiating in $\lambda$. Integrate again to obtain the bound $\exp(\lambda^2 L^2/2)$.
* Combining the two bounds gives variance proxy $258/N$ for $\mathbb E_\mu F-F$. The [proved mean][mean] exceeds $0.62$. Using the gap $0.02$ gives $\mu(Y^c)\le e^{-N/1290000}$.

## Consequence for the main theorem

Use the same balanced mixture of $\mu_Y,U_B$ for every prime and every circuit budget. A pointwise $2/3$ solver has conditional acceptance gap at least $1/3$, hence unconditioned gap greater than $2/15$. This applies also to the nonzero test of a probabilistic polynomial, so some polynomial already has that gap at its original degree. The [field bound][field] now gives $\Omega(N^{1/8})$ without majority amplification.

For a mixture of circuits each of modulus $p$, size at most $s\ge4$ and depth at most $h\ge1$, average the [upstream circuit inequality][adv]. Put $t=\lfloor\log_2 s\rfloor+5$ and $D=((p-1)t)^h$. As $2s/p^t<1/8$,

$$
1600^2\,\Xi(D)/\sqrt N>2/15-1/8=1/120.
$$

For $D\le N$, [the definition of $\Xi$][xi] gives $\Xi(D)\le4\cdot10^8D^3k$. Thus $D\ge c(N/k^2)^{1/6}$ for an absolute $0<c<1$, immediate also for $D>N$. Taking the $h$th root, using $c^{1/h}\ge c$ and $t\le3.5\log_2 s$, recovers the [claimed exponent][statement] uniformly in depth. This argument requires one prime per circuit as in the paper.

[Run the rational checks](promise.py) with <code>python3 promise.py</code> and compare [the log](promise.log). They verify the thresholds using five Taylor terms beyond the constant for the exponential lower bound. The conditioning argument is an independent written derivation. This review did not rebuild Lean or supply a definition for other list lengths.

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/5e4a4ba9b61e11dff274c90bf03e4de5854ed36e/findings-66-68/Forrelation.md#L1-L20
[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/README.md#L5-L9
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/intro.tex#L7-L20
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L21-L51
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L21-L35
[extract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds.lean#L28-L50
[amplify]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds/ProbabilisticDegree.lean#L66-L79
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds.lean#L109-L144
[diag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L47-L60
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L14-L28
[orth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Background/Hadamard.lean#L41-L45
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Fooling/Rounding.lean#L72-L81
[theta]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Fooling/Rounding.lean#L16-L40
[interp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L38-L41
[mean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Fooling.lean#L84-L111
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds/Advantage.lean#L20-L26
[adv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds/Advantage.lean#L59-L72
[xi]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L53-L54
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L29-L40
