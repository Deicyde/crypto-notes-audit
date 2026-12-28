# Note 147 · Exactly when a depth budget gives the wrong numerical bound

**Theorem 1.1 uses the actual depth.** The [paper][paper] and [Lean statement][statement] agree. A replacement of actual depth by any upper bound would fail at **every** input width $n\ge3$. On three bits the first failing upper bound is exactly **200,002**. We checked this with the original circuit and real-power definitions, including the strict inequality and the original two-gate witness size. The [earlier argument](../../circuit-inputs/Depth.md) derived the cutoff by hand.

Let $H=\lceil\log_2 n\rceil$, $a=n/H^2$ and
$$
B(n,d)=\frac{d-1}{10^5}\,a^{1/(d-1)}.
$$
The numerical theorem gives $B(n,d)<s$ for every threshold circuit of size $s$ and depth **equal to** $d\ge2$ computing parity on every input. The [definition of depth][path] uses a longest path from an input bit to the output. Its existence gives $d\le s$. The [proof][proof] needs this inequality to apply a bound on the sum of layer widths.

## Two correct versions with upper bounds

The [budget predicate][budgets] allows a circuit of size at most $s$ and depth at most $d$. It does not assert that either budget is attained. [Clamped.lean](Clamped.lean) proves directly from the pinned development that
$$
B(n,\min(d,s))<s.
$$
If $d>s$, the same function has a realization at depth at most $s$ by the [source size-to-depth conversion][budgetdepth]. And parity needs depth at least two. Thus the [source helper][helper] applies at the smaller budget. In particular one can take $s$ to be the actual size of a circuit under review.

For an unrestricted minimum size $L$ and $d\ge2$, the original expression $B(n,d)$ works for **every** circuit under depth budget $d$ exactly when
$$
d<L\qquad\text{or}\qquad B(n,d)<L.
$$
Below $L$ the helper applies directly. From $L$ on, an optimal circuit fits the depth budget, and conversely all feasible sizes are at least $L$. [Harness.lean](Harness.lean) checks this equivalence against the original predicates with the optimum supplied by its two defining properties. The [previous review](../../v1-audit/147/README.md) identifies $L=\lceil\log_2(n+1)\rceil$ by a separate argument. We need no general optimality assertion for either counterexample below.

## A failure at every input width

Put $m=\lceil\log_2(n+1)\rceil$. Using [the checked construction](../agreement147/Digits.lean) with $m-1$ layers of width one and a last gate gives parity in $m$ gates and depth at most $m$. The count fits in $m$ bits. Each gate reads the next digit after subtracting the previous digits' contributions. [The source conversion][weights] makes all these gates ordinary thresholds.

We have $a\ge1/2$. With $k=H-1$, use $2^k<n$ and $(k+1)^2\le2(2^k+1)$. For the latter, doubling the bound in the induction step leaves enough room for the new square when $k^2\ge4$, with two smaller cases checked directly. For $e=d-1>0$ the exponential tangent gives
$$
e\,a^{1/e}\ge e+\log a>e-1
$$
where the logarithm is natural. For every $d\ge100000m+2$ the displayed lower bound therefore exceeds $m$, even though our circuit fits the depth budget. This uses the same quantifier order as a proposed uniform numerical extension. It changes $d$ with $n$ and poses no problem for the [fixed-depth asymptotic statement][asymptotic].

For $n=3$ this gives a witness with two gates. The [depth lower bound][two] also gives a size lower bound of two. Here $a=3/4$, so $B(3,d)<2$ whenever $2\le d\le200001$. This proves the exact first failure. [Estimate.lean](Estimate.lean) handles the logarithms, ceiling and real powers. [Harness.lean](Harness.lean) joins the arithmetic to both the upper and lower bounds in the original circuit model.

## Replay and scope

With Lean 4.34.1 and the pinned checkout, from this directory set `repo` to its absolute path and run

~~~sh
here=$PWD
cd "$repo/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build ParityThreshold.Parity
lake env sh "$here/replay.sh" "$repo" > "$here/replayed.log"
cmp "$here/replayed.log" "$here/verified.log"
~~~

The [replay script](replay.sh) compiles the three files here and the published digit construction in a fresh directory against prebuilt dependencies. The [29 reports](verified.log) include the three original theorems on numerical size, fixed-depth asymptotics and approximation. Our run used the pinned modules and cached Mathlib. The result concerns the exact parity requirement in Theorem 1.1. A bound for average agreement would need a distinct argument.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L7-L20
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L20-L27
[path]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Definitions.lean#L41-L47
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity.lean#L31-L61
[budgets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L65-L82
[budgetdepth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Compose.lean#L151-L162
[helper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity.lean#L31-L50
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Counting.lean#L16-L24
[asymptotic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L27-L40
[two]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity.lean#L56-L61
