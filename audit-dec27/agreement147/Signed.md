# An agreement bound with arbitrary signs

The [paper, §1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L7-L20) separates exact parity from 99% agreement. The [Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L20-L40) do too. Theorem 1.1 requires exact computation. `MostInputsNeedFewerGates` gives an **upper** bound on the size needed for 99%. Here is an independent finite lower-bound check in the latter regime. The paper already credits Chen, Santhanam and Srinivasan for the fixed-depth asymptotic result. We make no priority claim.

For a circuit with layer widths $w_j$ including a single output gate, let $M=\prod_j(1+w_j)$. Under uniform input on $n\ge2$ bits, its agreement with parity is at most

$$
\min\left\{1, \frac12+\frac{(M-1)\binom{n-1}{\lfloor n/2\rfloor}}{2^n}\right\}.
$$

This bound allows a different input orientation for **every** gate. It charges each crossing at the central coefficient and need not be sharp. The common-orientation argument gives a sharper sum of consecutive binomial coefficients under its additional hypothesis.

## Signed counts

1. Count each edge of the Boolean cube once. Mark any edge on which at least one already exposed gate changes. Write $E$ for the **number** of marked edges. For the next gate $g$, collect the weights of repeated direct occurrences of each input. Orient that axis toward its preferred bit, one for a nonnegative total coefficient and zero for a negative one. On any unmarked edge all earlier gate values agree at both ends. The signed difference of $g$ along that orientation is therefore zero or one.
2. The signed difference summed over **all** edges is at most $P=n\binom{n-1}{\lfloor n/2\rfloor}$. Indeed an input matching $k$ preferred bits has $k$ incoming and $n-k$ outgoing edges, contributing $(2k-n)g(x)$. Choosing strict majority of preferred bits maximizes this sum pointwise. Its only crossings go from $\lfloor n/2\rfloor$ to $\lfloor n/2\rfloor+1$ matches. There are exactly $P$ of them, by specifying the changed coordinate and the matching subset of the remaining coordinates.
3. The marked edges contribute at least $-E$. Hence one gate adds at most $P+E$ newly marked edges. For all $w$ gates of one layer, use the same old marks and take the union. Thus $E'+P\le(w+1)(E+P)$. Starting at zero marks gives $E\le(M-1)P$.
4. Count a correct input as $+1$ and a wrong one as $-1$. On an unmarked edge the output is constant and parity flips, so the two scores cancel. On a marked edge their sum is at most two. Every input lies on $n$ edges. If $A$ inputs are correct, this gives $n(2A-2^n)\le 2(M-1)P$, as claimed.

## Application and limits

The [shared circuit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L16-L59) allows constants, repeated wires, earlier gates and direct inputs, with [unrestricted integer threshold weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L98-L125). Use the levels in the [size and depth predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L73-L82), dropping gates outside the output's ancestors. This leaves the output gate alone on the final occupied level. Skipped levels and direct input wires cause no difficulty in step 1. A direct input or constant output instead agrees on exactly half the inputs when $n\ge2$.

For $n=999$, six gates and depth at most four, the largest possible $M$ is $2\cdot3\cdot3\cdot2=36$, attained by balancing five gates across three levels below the output. Hence agreement is at most $0.941880$ rounded upward. **At least seven gates are necessary for 99%**, even with arbitrary signs. The bound for seven gates exceeds one before clipping, so it does not settle whether seven suffice. For fixed $d\ge2$ and $s\ge1$ gates, $M\le2(1+(s-1)/(d-1))^{d-1}$ by padding the lower levels with zeros and applying the arithmetic–geometric mean inequality. The central binomial estimate therefore forces $s=\Omega_d(n^{1/(2d-2)})$ for any fixed positive advantage over one half, with the constant also depending on the advantage. This is consistent with both upstream claims.

## Checked scope and replay

[Signed.lean](Signed.lean) uses only Std. It proves the maximum signed sum on a recursively enumerated Boolean cube, the per-gate and per-layer accounting, the layer product and the final integer agreement inequality. When $n-1$ is odd, its Pascal recursion uses the upper central index, equivalent by symmetry to the lower one. `Gate.positive` is the local monotonicity condition in step 1. `agreement` also requires the output to stay fixed on unmarked edges. The transfer from the upstream circuit to these hypotheses is justified on paper above. Lists of length $n$ represent inputs. All gate outputs can be extended by zero at other lengths, since an edge preserves length. Width balancing, numerical evaluation and the asymptotic estimate are outside the Lean proof.

Run from this directory with Lean 4.34.1 and compare to the eight Signed147 entries in [expected.log](expected.log).

```sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true -Dpp.fullNames=true -R . Signed.lean
python3 - <<'PY'
from math import comb
from fractions import Fraction
bound = Fraction(1, 2) + Fraction(35 * comb(998, 499), 2**999)
assert bound < Fraction(941880, 1000000) < Fraction(99, 100)
print(float(bound))
PY
```
