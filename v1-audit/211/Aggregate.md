# Note 211 · Does the rank theorem need each step to be nearly uniform?

**One joint entropy bound suffices.** We removed the two requirements on each individual argument and checked a replacement proof of [Theorem 1.1][theorem] in Lean. The new hypothesis really is weaker. With three inputs, [the intermediate inequality in the original induction can fail](Points.md) even when the joint bound holds and every outcome comes from polynomials. The published construction meets the original stronger requirements.

This also answers a question about the [halving proposition][half]. A random draw can be bad. [Two expansions on one draw](Systems.md) can disagree about whether the remainder is small enough. At order four [every permitted Taylor expansion on another draw](Taylor.md) leaves 23/24 of the original analytic rank. Even so, **both targets hold on the same draw with probability strictly greater than $2^{-k}$**, already for the upper bounds used to choose the split. We prove this extra statement for every law satisfying the weaker conditions.

## What we changed

Write $d=k-1$, $A=2^d$, $\eta=1/(4dA)$, and let $F$ be the vector-valued map of analytic rank $r$. Use the [paper's sampling order][sample]. The old point $u$ is a uniform zero. The new point $p$ consists of the constant terms of the jets $z$. A jet records the value and the mixed derivatives in the $d$ directions. Use field elements as the unit of entropy. Let $n_i$ be the dimension of argument $i$, $n=\sum_i n_i$, $\rho_i$ the expected rank of the system at step $i$ and $R=\sum_i\rho_i$. The Lean tensor version pads the spaces to a common dimension.

Keep the [starting entropy and stage equations][family]. Replace both per-argument bounds with

$$
H(z\mid u)\ \ge\ A\big(n-(1+\eta)R\big).
$$

The [original construction][construct] supplies this by summing just the jet estimates, using the chain rule in reverse order. We removed the separate conclusion for ordinary evaluation from the [grid lemma][grid] in the replay. We still use interpolation of ordinary values earlier to bound the dimension of the solution space. The stronger field-size premise of [finding 56](../../statement-comparisons/Grid.md) remains in that step. The replay keeps the original degree choices and the threshold $Q\ge4^{k^2}$.

For [finding 61](../../statement-comparisons/Conditioning.md), the distinction is between constructing the distribution and using it. The construction still conditions on the old point and later jets to prove the estimate. The rest of the argument can discard the separate lower bounds altogether. The [examples with two and three inputs](Points.md) change the dependence between arguments. They are excluded by the original sampling rule.

## Where the original induction can be replaced

Number the inputs from 1 to $d$. Measure the entropy lost inside the allowed kernel by

$$
\delta_i=n_i-\rho_i-H(p_i\mid u,p_{>i}),\qquad
e=\sum_i\delta_i=n-R-H(p\mid u).
$$

Each $\delta_i$ is nonnegative because the conditioning fixes the system and the stage equations put $p_i$ in its kernel. Set $\phi_i=n-H(u_{\le i},p_{>i})$. Then $\phi_d=r$. As in the [rank calculation][ranks], conditioning on the other arguments bounds the old coordinate's entropy above by $n_i-\rho_i$. Conditioning on those arguments reveals at most the information in $(u,p_{>i})$, so the new coordinate's entropy is at least $n_i-\rho_i-\delta_i$. Consequently

$$
\rho_i\le\phi_i,\qquad \phi_{i-1}-\phi_i\le\delta_i,\qquad
R\le d(r+e).
$$

The last inequality follows by summing the changes back from $\phi_d$. The argument in [Gaps.lean](Gaps.lean) and [Charge.lean](Charge.lean) allows the entire loss to occur at one step. It avoids the published multiplicative estimate $\phi_{i-1}\le(1+\eta)\phi_i$.

Let $s$ be the Jacobian rank of the enlarged system, $Y$ its defect, $J=\mathbb E s$, $t=\mathbb E Y$ and $X=(A-1)s$. The [Taylor bounds][split] put the main partition rank below or equal to $X$ and the remaining analytic rank below or equal to $Y$. The [count of deformations][defect] gives

$$
H(z\mid u)\le H(p\mid u)+(A-1)(n-J)-t.
$$

Set $q=(A-1)(J-R)$. The [triangular Jacobian][paperproof] gives $q\ge0$. Keeping the loss $e$ when combining the two entropy inequalities gives

$$
q+t+e\le A\eta R\le (r+e)/4,
\qquad q+t+3e/4\le r/4.
$$

The same $e$ that allowed larger intermediate ranks now reduces what can be spent on excess rank and defect. For $C=4d(A-1)/3\ge1$, [Budget.lean](Budget.lean) proves

$$
\mathbb E X+C\mathbb E Y
\le d(A-1)(r+e)+C(q+t)\le Cr,
\qquad \mathbb E Y\le r/4.
$$

## Two consequences

**The theorem.** The cost bound passes through the original restriction to the input spaces. If the bound $\operatorname{prank}(F)\le Cr$ fails over a large enough field, take a counterexample of least analytic rank on those spaces. There are finitely many maps, and the zero map is excluded. In each split charge the main partition rank plus $C$ times the remaining analytic rank. If the remainder has rank at least $r$, the charge is at least $Cr$. Otherwise minimality and subadditivity force it to be strictly greater than $Cr$. The latter case occurs with positive probability since the mean remaining rank is at most $r/4$. This contradicts the budget. [Descent.lean](Descent.lean) replaces the [original extremal argument][repeat] and weakens the improved estimate to the original bound for use downstream. The [all-field, large-field, bias and exponential conclusions][main] all recheck with their [statements][statements] unchanged. See also the [earlier constants analysis](../../tensor-rank/Exponent.md), which used separate evaluation bounds.

**A simultaneous guarantee.** Put $B=2dA$. If either $X>Br$ or $Y>r/2$, then $X+2BY>Br$, since both quantities are nonnegative on the support. But

$$
\mathbb E(X+2BY)\le Cr+(2B-C)r/4=d(2A-1)r.
$$

If any draw in the support fails, strict comparison with $Br$ times the failure indicator proves that the success probability exceeds $1/(2A)$. If every draw succeeds the result is immediate. [Chance.lean](Chance.lean) handles $r=0$ as well. The probability refers to the tensor family before restriction. Restriction can only decrease the two ranks. The [paper][half] asks for two bounds in expectation. The simultaneous estimate is an additional conclusion and is unused in the new descent.

## Reproduction and limits

Run `sh replay.sh /path/to/crypto-notes` with Lean 4.34.1, Python 3.10 or newer and an absolute `LEAN_PATH` for the matching Mathlib build. [The generator](aggregate.py) reads Git objects at the linked revision. It groups 58 common modules and 10 downstream modules, 32 note and 36 shared in total. The control keeps the original bodies. The revision changes seven downstream modules and keeps the enlarged system, multiplication and main modules intact. [The script](replay.sh) compares both Lean logs and reruns all three example checks.

[The traversal](Trace.lean) follows proof values inside the PartitionRank namespace. Each of four conclusions reaches 34 selected declarations common to both versions. Only the [original](Original.log) uses the two individual lower bounds. Only the [revision](Revised.log) uses the joint hypothesis and additive estimate. All 59 original and 62 revised axiom reports use only standard Lean axioms. The separately compiled and combined checks gave identical logs. The traversal reports selected dependencies and can miss paths through other namespaces. This was a scoped replay, without a build of the entire upstream repository. The examples in the companion pages are written arguments with computational checks.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/intro.tex#L17-L25
[half]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L5-L10
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L17-L49
[ranks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L54-L64
[paperproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L74-L114
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L75-L87
[construct]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L86-L117
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Solutions/BoundedDegree.lean#L99-L139
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L18-L50
[defect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Defect.lean#L39-L58
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L14-L45
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L15-L55
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Statements.lean#L20-L49
