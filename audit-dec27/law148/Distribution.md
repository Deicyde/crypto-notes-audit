# Note 148 · A probability-one check on Theorem 1.2

**Result.** Under the product law below, almost surely every language in the hierarchies of [Theorem 1.2][thm] disagrees with the Lean witness on half the inputs on average, giving each length equal weight. This remains true when a computation queries other lengths. The theorem requires only existence. Its [formal diagonalization][diag] uses Baire category, which alone gives no probability-one conclusion.

## Which errors?

The [paper’s witness][paper] contains only strings of the form $1^k$. [Lean][tables] accepts **all** strings of length $k$ when the table $T_k$ is YES. Both witness the same existential theorem. Let $b_k$ be this table's YES bit. Fix a prime and a [shallow machine][machine] $M$. Choose in advance a distribution $q_k$ on the length-$k$ strings. Define

$$
e_k(T)=\Pr_{x\sim q_k}[M^{O(T)}(x)\ne b_k].
$$

Take uniform $q_k$ for Lean or point mass at $1^k$ for the paper. For the paper's unary language, a constant rejector has at most $2^{-k}$ error on uniform strings, so this distinction matters.

## Conditioning and circuit budget

For $k\ge21$, let $N=2^k$ and independently across lengths draw $T_k$ from the equal mixture of $\mu(\cdot\mid Y)$ and $U(\cdot\mid B)$ in the [earlier check][prior]. Here $Y$ is YES and $B$ is NO. Fix arbitrary promised tables below 21, possible by [existence of YES][mean]. The mixture weights are assigned *after* conditioning. The oracle is `oracleOf T`, so its empty string is absent. Its table bits need not be independent within a length.

A second-moment argument suffices to recheck the discarded mass. In the [paper's rounded Gaussian law][round], put $a=\theta(Z)$, $b=\theta(HZ)$, $F=x^\top Hy/N$ and $g(Z)=a^\top Hb/N$. Conditional on $Z,y$, the independent signs $x$ give variance at most $1/N$ by orthogonality. Conditional on $Z$, the variance of the resulting mean $a^\top Hy/N$ is at most $1/N$ in the independent signs $y$. Also $\|\nabla g\|\le16/\sqrt N$ by the derivative bound eight. Apply [Gaussian interpolation][interp] with $G=(Z,Z)$, $\tau=1$ and $u(v,w)=g(v)g(w)$. The derivative from independence to equality is an expected inner product of gradients, at most $256/N$. All required derivatives are bounded, and bounded convergence gives endpoint continuity. Thus $\operatorname{Var}g\le256/N$ and $\operatorname{Var}_\mu F\le258/N$. The [proved mean][mean] exceeds $0.62$, so Chebyshev gives $\mu(Y^c)\le645000/N$. Under $U$ the second moment is $1/N$, giving $U(B^c)\le10000/N$. Both conditionings are defined. Conditioning changes an acceptance probability by at most the discarded mass, by splitting the original law on the conditioning event and its complement. The combined effect on a Boolean acceptance gap is at most $655000/N$.

Let the depth be $h$ and choose a nondecreasing polynomial bound $P(k)\ge s(j)$ for all $j\le k$, where $s$ is the exponent in `Shallow`. The source [also uses a monotone majorant][mono]. Freeze every table **except** $T_k$. By [substitution][subst], the output for any input of length $j\le k$ is a circuit in $T_k$ of size at most $2^{P(k)}$ and depth $h$. This holds even for $j<k$. The [adaptive transcript simulation][adapt] already included all answer-dependent queries. Each function depends on finitely many tables, so all random variables here are measurable.

Take $A=P(k)+3$, $t=A+k+5$, $D=((p-1)t)^{h+2}$. A single output or the XOR of two such outputs with a fixed bit uses at most $2\cdot2^{P(k)}+3\le2^A$ gates and depth at most $h+2$, using two ANDs and an OR with [free negations][gates]. The [circuit inequality][adv] uses the [absolute difference of raw acceptance probabilities][abs]. Together with the conditioning bound this gives absolute gap at most

$$
\delta_k=1600^2\Xi(D)2^{-k/2}+2^{-k-4}+655000\,2^{-k}.
$$

Here $2\cdot 2^A/p^t\le2^{-k-4}$. By the [formula for $\Xi$][xi], $\sum k\delta_k<\infty$ for each fixed machine and prime. Use $\delta_k=1$ below 21.

## One free table controls each pair

Set $X_k=1-2e_k$. For fixed $j<k$ and inputs $x,y$ of lengths $j,k$, the product of their correctness signs equals $(-1)^{C(T_k)\oplus b_k}$ with $C=M(x)\oplus M(y)\oplus b_j$. The bit $b_j$ is fixed when all other tables are frozen. Neither machine answer needs to be fixed. By the balanced mixture, the conditional expectation of this product equals the YES minus NO acceptance gap of $C$. The bound is uniform over the frozen tables. Average over $x,y$ independently according to $q_j,q_k$ and then over frozen tables to obtain $|\mathbb E X_jX_k|\le\delta_k$. The same argument with a single output gives $|\mathbb E X_k|\le\delta_k$, also conditional on any positive-probability cylinder avoiding $k$.

For $S_K=\sum_{k=1}^K X_k$, the diagonal terms are bounded by one. Hence $\mathbb E S_K^2\le K+2\sum k\delta_k$. Chebyshev at $K=m^2$ is summable for every fixed positive tolerance. Borel–Cantelli and countably many tolerances give $S_{m^2}/m^2\to0$ almost surely. Between squares the sum changes by at most $2m+1$. Thus $K^{-1}\sum_{k=1}^K e_k\to1/2$ almost surely.

## Scope

Intersect the probability-one events over the [countable covers][cover] and primes in the [upstream application][apply], including the stated same-prime finite stacks. This works for every language in those covered classes relative to the sampled oracle, since one index represents that language on the entire input domain. It does **not** give a simultaneous event for all maps satisfying `Shallow`. For each realized sequence an oracle-independent, nonuniform map can hardcode its answer bit at every length using constant circuits. The average weights each length equally. Pointwise convergence of $e_k$ fails even for a constant rejector, whose errors are independent fair bits at large lengths. The [quantum upper bound][apply] applies to every oracle constructed here because every table satisfies the promise.

## Checked finite argument

[Variance.lean](Variance.lean) proves the product-to-XOR identity and the exact factor in the balanced expectation (`pair_gap`). It then bounds the finite second moment using a normalized linear expectation over an ordered commutative ring. `mixed_moment` allows an arbitrary finite convex mixture of fixed-input tests at each length. Its hypotheses bound the expected product of each pair by one at equal lengths and by the corresponding $\delta$ at distinct lengths. For any finite prefix, use the finite marginal containing all queried tables, with zero-based indices for the lengths under consideration. The Gaussian and circuit estimates, the application to those marginals, and the passage to probability one are written arguments. The standalone check imports only Std.

Replay with Lean 4.34.1 and compare with the seven Variance148 entries in [expected.log](expected.log).

```sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true -Dpp.fullNames=true -R . Variance.lean
```

[thm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L42-L54
[diag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L62-L97
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L89-L96
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L14-L41
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L19-L32
[prior]: https://github.com/Deicyde/crypto-notes-audit/tree/929fc7c84d298361bbc3ee316aa5a402b2b25ab0/v1-audit/148
[mean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Fooling.lean#L100-L122
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L21-L35
[interp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L38-L41
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L75-L81
[subst]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L24-L45
[adapt]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L95-L122
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L105-L123
[adv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds/Advantage.lean#L59-L72
[xi]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L53-L54
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Classes.lean#L16-L18
[apply]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle.lean#L20-L39
[abs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds/Advantage.lean#L20-L21
