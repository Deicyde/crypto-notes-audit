# Note 209 · Do both changes to the round experiment matter together?

**The OR lower bound survives both changes.** We rebuilt the proof in Lean using the paper’s test on every eligible derivative and its independent, unbounded geometric lifetimes at the same time. The original and revised proofs establish [the same theorem][main] for every characteristic-zero field and every error from $2^{-n}$ through $1/3$. The [corollary about functions that depend on every input][cor] also survives.

There is a real difference between the experiments. In a single good round, even for $\kappa=1$, finding [59](../../../statement-comparisons/Admissibility.md) permits an [arbitrarily large ratio between the products of the growth factors](Product.md). Finding [60](../../../statement-comparisons/Lifetimes.md) can [move the loss in either direction](Tail.md). Coupling the two experiments and claiming that one always has the smaller loss would be wrong.

The proof needs an **average of logarithms**. For example, in the [degree-five example](tail.log) with $\kappa=2$, $d=5$ and one bit freed in the first step, capping increases the product by a factor of $4/3$. That single assignment changes the log loss by $\ln(4/3)$. It says nothing by itself about whether the average exceeds $0.34\kappa$. We tested the average directly.

## Recovering the actual test

The [printed definition][test] admits an integer guess only in a strict window below the greatest nonempty guess and only if **each derivative** has degree at most $3\kappa b$. The [upstream formal definition][formal] asks whether the union is the support of **some polynomial** of that degree. Existence of such a polynomial follows from the derivative test by the finite union lemma. The converse can fail.

[Integer.lean](Integer.lean) makes the admissible family range over integers. It proves three relevant facts.

1. The threshold for the remaining lifetimes is $\max(0,D-\kappa b)$. The inequality for every later layer is exactly [the paper’s candidate condition][candidates] after reindexing. Several guesses can produce the same union.
2. If a printed guess passes, its shifted value passes the natural-number window. Conversely a shifted value $d$ that passes lifts to $d+\kappa b$. This proves equality of the **families of unions** under the same derivative test, without requiring a bijection on guesses.
3. For a multilinear polynomial $Q$, the derivative in $W$ has degree at most $k$ on the cube exactly when each monomial $S$ of $Q$ containing $W$ satisfies $|S|\le |W|+k$. For the reverse inference from cube values, take a degree-bounded representative and differentiate in $S\setminus W$ at the origin to recover the coefficient. This is why a different representative of the same derivative function cannot conceal an excessive degree. It is a stronger requirement than matching its support.

The [collector](collect.py) uses this monomial test in the revised integer definition. The [good-round proof][good] supplies a degree bound for every candidate. The finite union lemma is applied only when a support bound is needed in the [loss estimate][loss].

## Removing the cap without passing a maximum through a limit

Write $x$ for the vector of lifetimes. [Geometric.lean](Geometric.lean) proves that the weights

$$
w(x)=\prod_i (1-\theta)\theta^{x_i},\qquad \theta=2^{-24},
$$

sum to one. The key is to choose the auxiliary cap **after** choosing a finite set of vectors. Choose $H$ larger than every coordinate in that set and at least $m$. On every selected vector, its weight is exactly its mass in the [finite experiment][cap] with cap $H$. All remaining contributions to any nonnegative expectation can be dropped for an upper bound. The mass strictly inside the cap is $(1-\theta^H)^n$, which tends to one.

[Unbounded.lean](Unbounded.lean) sums the loss for each vector up to its own maximum coordinate. All later terms vanish because no bit is freed. In the auxiliary experiment the maximum coordinate is at most $H$, and the remaining terms up to $H$ are nonnegative. Thus every finite partial sum of the true weighted loss is at most $0.34\kappa$. This proves summability and the same bound for the full sum, for each fixed round. There is no assumption that truncating a given vector preserves its winning guess or its loss.

The paper also [conditions on the surviving set][conditional]. Given $T_j=T$, the residual lifetimes on $T$ are independent and have the original geometric law, since $\Pr[\lambda_i\ge j+t\mid\lambda_i\ge j]=\theta^t$. Take the lemma `true_loss` with index type $T$, the restricted polynomial, and starting round zero. All its coordinates are initially present. Summing first over steps or first over vectors gives the same value by nonnegativity. This conditioning argument is written out here. The Lean proof of the main bound uses the unconditional estimate directly.

For fixed $x$, average over the $m$ rounds. Let $Y(x)$ be the average loss and $Z(x)$ the average fraction of the cube where the restricted polynomial is nonzero. With $q=0.9$, $c=2^{1-\kappa}$ and $a=0.34\kappa/q$, the tangent inequality for the exponential gives

$$
Z(x)\ge c e^{-a}\big(q(a+1)-Y(x)\big).
$$

The good-round fraction is at least $q$ for every $x$. On bad rounds the discarded contribution to the lower bound is nonpositive. Sum this inequality over finite sets of vectors with weights $w(x)$. The loss term costs at most $qa$, and the weighted support term is at most the probability of a nonzero value in the scale mixture, by the same interior-mass argument. Letting the finite sets increase to total mass one gives at least $qce^{-a}\ge1.8/3^\kappa$. This is [Theorem 5.1][scales]. The [rest of the lower-bound argument][finish] is unchanged. The [numerical check](Constants.md) separately verifies the two rounding cases and gives a stronger denominator of 1576 by a written argument. Both Lean builds retain 3300.

## Reproduction and limits

Run `sh replay.sh /path/to/crypto-notes` here with Lean 4.34.1, Python 3.10 or later, and an absolute `LEAN_PATH` for the pinned project’s Mathlib dependencies. The [script](replay.sh) builds in a temporary directory and compares two Lean transcripts and three Python outputs. It reads upstream files from Git at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

The [original](Original.log) and [revised](Revised.log) transcripts show the six conclusions, including the arbitrary-distribution version, and the selected proof dependencies. The six propositions and the definitions of the mixture, candidates and derivative union print identically. All 36 original and 48 revised axiom reports use only propositional extensionality, classical choice and quotient soundness. The [trace](Trace.lean) follows proof values inside the OrDegree namespace. In the revised build the original scale theorem and its expectation lemma are absent. The replacement still uses the upstream good-round count, finite loss estimates, support bounds and final reduction. This checks the two disputed definitions together. It does not independently rederive every background lemma.

The replay groups 68 complete source bodies and excerpts of [Sanity][sanity] and [Main][entry]. It omits the separate contrasts and examples. We did not run a full project build. The sharp examples, the conditional reading and the improved constant have written proofs. The finite Python tests check examples and arithmetic.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L32
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L34-L38
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L65-L79
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Unions.lean#L67-L86
[candidates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L42-L51
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/GoodRound.lean#L26-L51
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Loss.lean#L91-L116
[cap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Rounds/Lifetimes.lean#L19-L41
[conditional]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L81-L92
[scales]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/rounds.tex#L5-L17
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L58-L65
[sanity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Sanity.lean#L59-L113
[entry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Main.lean#L8-L58
