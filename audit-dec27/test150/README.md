# Note 150 · How much padding relates the two cubics?

**Theorem 1.2 survives an independent test.** At each fixed depth, a circuit for either witness computes the other after increasing the input length by a constant factor, fixing some bits to zero, and renaming the remaining bits. The substitution adds no gates or depth. At depth three an input length of **exactly $4n$ works in both directions** for all sufficiently large $n$. Every fixed multiplier below four fails for this kind of restriction.

This addresses [finding 105](../../v1-audit/150/README.md) from a different direction. The equal-length truth tables can disagree on nearly half their entries under any permutation. Yet the exact circuit bounds transfer across lengths without redoing the switching argument. The [separate error estimate](../cubic150/README.md) concerns uniform inputs. Restriction to a small subcube alone cannot transfer that estimate.

## What the theorem needs

The [paper’s Theorem 1.2][intro] and [Lean’s EveryDepth][stmt] put the depth before the existential choice of family. The family may depend on the fixed depth. Lean asks for a single polynomial-time evaluator for that family, degree at most three at every length, and both bounds for every sufficiently large length. Its upper bound comes from [the end of Section 11][paper]. An explicit positivity assumption on the upper exponent constant is unnecessary. The lower bound forces it to be positive, and [the proof][proof] gives $4(D-3)+8$.

The proof uses the [formal choice of group count][formal] for both bounds, [pads the inputs][pad] and [proves degree and polynomial time][poly]. A search of the pinned Lean files found no later use of `every_depth` imposing any particular witness. The [gate convention][gates] allows more signs, with [conversion back][signs] costing at most a factor two for the upper bound. The [formal verification section][verify] explicitly allows parameter changes. There is no new specification defect here.

## A sharp threshold for restrictions

Set $p=D-1$, $\beta=1/p$ and $m=n-\lceil n^{0.99}\rceil$. Write $P_n$ for the paper’s Section 11 family and $L_n$ for Lean’s family in Theorem 1.2. This comparison at $D=3$ uses Section 11, **not** the separate Theorem 1.1. Their leading group counts are $a_P(n\log_2 n)^\beta$ and $a_L(n\log_2 n)^\beta$, where

$$a_L=1,\qquad a_P=\left(\frac{50^{D-2}}{100p}\right)^\beta.$$

Call the larger input instance the source $S_{\lceil\lambda n\rceil}$ and the desired function the target $T_n$, with $\lambda\ge1$. Allow constants and a renaming in which each target input occurs at most once. Ignored target inputs may be omitted. The impossibility results also allow complementing retained bits. They leave open substitutions that repeat inputs or compute linear combinations.

Put $q=a_S/a_T$. The infimum of constant multipliers giving this restriction at every sufficiently large length is

$$\lambda_*=\max\left\{q^{-1/\beta},q^{1/(1-\beta)}\right\}.$$

| Source | Target | Depth | Multipliers that work eventually |
|---|---|---|---|
| Paper | Lean | 3 | $\lambda\ge4$ |
| Lean | Paper | 3 | $\lambda\ge4$ |
| Paper | Lean | 4 | $\lambda>\sqrt{25/3}$ |
| Lean | Paper | 4 | $\lambda>25/3$ |
| Either | Other | $D\ge5$ | $\lambda>\lambda_*$ |

### Sufficient room

In the [paper][def] and [formal definitions][defs], a group of data bits contributes its parity. Each pair of groups in a common block has its own coefficient bit. Multiply that bit by the two parities and sum over pairs in $\mathbb F_2$. With $r$ groups, the block capacity is $h=\lceil r^{0.9}\rceil$ and there are $B=\lceil r/h\rceil$ blocks. Group lengths are $\lfloor m/r\rfloor$ or $\lceil m/r\rceil$ by [the interval formula][groups]. The sparse coefficient slots fit eventually since $rh=O((n\log n)^{0.95})=o(n^{0.99})$.

Write $g=m/r$ for the mean group length. The limiting ratios of source to target are

$$R=\lim r_S/r_T=q\lambda^\beta,\qquad G=\lim g_S/g_T=\lambda^{1-\beta}/q.$$

When $R>1$ and $G>1$, the source eventually has at least $B_T$ **full** blocks, each with at least $h_T$ groups. Indeed $\lfloor r_S/h_S\rfloor/B_T\to R^{0.1}$. Also $\lfloor g_S\rfloor\ge\lfloor g_T\rfloor+1$. Place target block $b$ in source block $b$, group $i$ within that block in the corresponding group, and use the first required data slots in each. Keep exactly the corresponding coefficients. Zero all other inputs. This preserves every summand, including in a partially filled last target block. Both strict inequalities hold exactly when $\lambda>\lambda_*$.

### Why less space cannot work

The unique multilinear polynomial on the Boolean cube records exactly which degree-three monomials occur. One can recover each coefficient by summing the function over the subcube supported on that monomial’s variables. A restriction with distinct surviving variable names sends every surviving cubic term to a distinct cubic term. Fixing any of its bits lowers its degree, and complementing a bit preserves its degree-three part. Consequently target cubic monomials inject into source cubic monomials in a way that preserves incidence with every retained variable.

Each target coefficient belongs to at least $\lfloor g_T\rfloor^2$ cubic monomials, one per pair of data bits in its two groups. A source data bit belongs to at most $h_S\lceil g_S\rceil$ monomials, since it can pair only with bits in the same block. This is $o(g_T^2)$, as $h_S/g_T=O(n^{1.9\beta-1}(\log n)^{1.9\beta})\to0$. Unused inputs belong to none. Thus every target coefficient must come from a distinct source coefficient, even if we allow arbitrary mixing of the roles when choosing the renaming.

Two inequalities follow. The source must have at least as many coefficients, and since each source coefficient occurs at most $\lceil g_S\rceil^2$ times, $\lceil g_S\rceil\ge\lfloor g_T\rfloor$. Counting the full blocks of pairs and the one possible partial block gives

$$E(r)=\lfloor r/h\rfloor\binom h2+\binom{r\bmod h}2=\tfrac12r^{1.9}(1+O(r^{-0.1})).$$

Thus $R\ge1$ and $G\ge1$ are necessary. Below $\lambda_*$ at least one fails.

### What happens at equality

All logarithms below are base two. Let $A=100/50^{D-2}$. Substituting $r=500(s+4)$, $k=s+3$, $\ell=\lceil 50k/\log r\rceil$ into the [paper’s threshold][paper] gives

$$M(s)=r(1+20\ell(10k)^{D-3})=\frac{A r^p}{\log r}\left(1+O\left(\frac{\log r}{r}\right)\right).$$

Maximality gives $M(s)\le m<M(s+1)$. The change from $r$ to $r+500$ leaves the same relative error bound, so the estimate holds for $m$ too. Taking logarithms gives $p\log r=\log n+\log\log n+O(1)$ using $m/n=1+O(n^{-0.01})$ and $\log r\sim\beta\log n$. Substituting this back before taking the $p$th root yields

$$r_P(n)=a_P(n\log n)^\beta\left(1+\beta\frac{\log\log n}{\log n}+O(1/\log n)\right).$$

Lean’s $r_L(n)=\lceil(m\log m)^\beta\rceil$ has relative error $O(1/\log n)$ against its leading term. Evaluating at $\lceil\lambda n\rceil$ for fixed $\lambda$ changes the relative correction only by $O(1/\log n)$ after accounting for the leading $\lambda^\beta$.

At $\lambda_*$ exactly one limiting ratio equals one. In that ratio the first correction has size $\delta=\beta\log\log n/\log n$, which dominates all block, coefficient and group rounding errors. It is positive for the group-count ratio when the paper is the source and for the group-length ratio when the paper is the target. It is negative in the reverse cases. At depth three $a_P=1/2$, so the tight ratio has positive correction in **both** directions. If group count is tight, the ratio of full source blocks to target blocks is $1+0.1\delta+o(\delta)$. If length is tight, the excess length grows without bound. The sufficient room test applies. At $D\ge4$, $a_P>1$ reverses the signs at the tight ratios. Either the coefficient count or the length condition then fails.

## Consequence and verification

For any fixed multiplier above both thresholds, [substitution][subst] gives $\operatorname{size}_D(T_n)\le\operatorname{size}_D(S_{\lceil\lambda n\rceil})$. For the reverse bound at length $n$, place $S_{\lfloor n/\lambda\rfloor}$ in $T_n$ using the strict margins in the same proof. No monotonicity in the input length is needed. Both lengths preserve the order of $(n\log n)^\beta$, so matching exponential-order bounds for either family imply them for the other. This argument does not recover the paper’s exact intermediate $2^s$ estimate. [Finding 105](../../v1-audit/150/README.md) treated that separately.

Run `sh replay.sh` in this directory. The [script](replay.sh) checks both files under Lean 4.34.1, rejects placeholders and warnings, and compares all 13 dependency reports to the [log](expected.log).

* [Restriction.lean](Restriction.lean) checks the original group inequalities against the interval endpoints, bounds their lengths, and proves the finite restriction identity for arbitrary input arrays under the displayed room conditions. The Boolean model uses XOR and AND for field addition and multiplication and uses the within-block indices of each pair. Empty groups fill the unused part of the last block.
* [Obstruction.lean](Obstruction.lean) proves the necessary coefficient and length comparisons from an injective incidence map, the stated incidence bounds and the strict gap between target coefficients and source data bits.

The translation to upstream definitions, derivation of the incidence map and its degree bounds, asymptotics, and circuit application are written arguments. This check uses Std and does not rebuild Mathlib or the upstream project.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/intro.tex#L24-L29
[stmt]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Statements.lean#L23-L28
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/depth.tex#L7-L25
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Main.lean#L35-L50
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/GreaterDepth.lean#L82-L103
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Explicit.lean#L21-L71
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Explicit.lean#L120-L131
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Definitions.lean#L28-L41
[signs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Sanity.lean#L25-L72
[verify]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/formal.tex#L1-L5
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/prelim.tex#L23-L29
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Definitions.lean#L60-L76
[groups]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Parities.lean#L185-L205
[subst]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Circuits.lean#L95-L111
