# Note 177 · Can the short proof with small coefficients be recovered?

**Yes. On the actual family, at most $2^{15k}$ ordinary cutting-planes lines suffice, with coefficients of absolute value at most two and right sides of absolute value at most $28K+13$.** Here $k$ is the parameter of Theorem 1.1, $K$ is the word length, and $w≥9$ suffices for this upper bound. The proof uses one local search per input, gate or final comparison. A [Lean check](Local.lean) converts such searches into ordinary derivations. The application to the formula below is a written proof.

[Section 2.6](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/idea.tex#L88-L91) claims $2^{O(k)}$ lines. The [upstream proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Optimality.lean#L149-L176) counts narrow clauses over the full variable set, leading to the [disclosed](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/README.md#L46-L56) bound [$(1500m)^{75k}$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L16-L27) for $m$ clauses. Both give the [formal asymptotic upper bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L26-L36). The calculation here recovers the more precise claim.

## What the separation requires

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/intro.tex#L12-L20) and its [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L13-L24) require a linear refutation with large coefficients and an exponential lower bound with small coefficients. The small-coefficient upper bound above is a separate tightness claim. The [construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Main.lean#L30-L54) chooses the numbered family and $k$ before the tolerance in the exponent. Its [printing condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Definitions.lean#L48-L55) gives at least $i$ clauses at index $i$. Even given the desired clause count $m$ instead, one can enumerate indices through $m$ in polynomial time and select a match at every realized size. The finitely many early indices outside any eventual guarantee contribute only finitely many sizes.

[Finding 57](../../v1-audit/177/Rows.md) changes intermediate deletion decisions. The [downstream theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L75-L79) still takes every admissible game and every sufficiently short covering diagram. [Its proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L105-L123) constructs the surviving sets internally. A proof line gives one node, including for [two-premise semantic inference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CuttingPlanes.lean#L39-L50). Regardless of its right side there are [at most $vB+1$ row scores](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L51-L83) on $v$ variables with absolute coefficients at most $B$.

We checked the [previous estimate depending on the proof’s own length](../../v1-audit/177/README.md#coefficients-that-depend-on-the-proofs-own-length) separately. Let $ℓ=⌈\log_2 w⌉$ and $k=8wℓ$. With $L≤2^{w-3}$ lines, $v≤180m$ and $180m≤2^{w-4}$, the Lean lemma `row_budget` proves

$$B≤(m+L)^{3ℓ}\quad\Longrightarrow\quad vB+1≤2^{4wℓ}.$$

The [variable estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L39-L56) and [growth bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L111-L137) supply these size hypotheses eventually. The right side is [at most $R$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L75-L86). This contradicts the node requirement, even for any fixed polynomial allowance in $m,L$ once $w$ is large enough. The [variable renaming](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L29-L37) works in both directions. The lower bound survives.

A [separate numerical check](First.md) finds the first parameter where the lower bound beats the actual clause count. It verifies the hypotheses directly at $w=133$, before the general estimate kicks in at 160.

## How to keep the small-coefficient proof local

A partial assignment $p$ forbids itself by the line

$$\sum_{p_i=0} x_i-\sum_{p_i=1} x_i ≥ 1-\#\{i:p_i=1\}.$$

The empty assignment gives $0≥1$. A falsified [clause axiom](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CuttingPlanes.lean#L20-L37) has exactly this form on its distinct variables. A falsified clause cannot contain both signs of any variable, and repeated literals count once under the membership test.

For each input or gate $g$ in increasing [rank](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Circuit.lean#L18-L31), list every assignment to its two $K$-bit values with $Q_g<P_g$. Derive the line forbidding each such assignment. Branch on all remaining distinct variables in its local clauses and the two argument comparisons.

* At an input the [input clauses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula.lean#L36-L46) already rule out every bad assignment. At a gate, a complete local assignment either violates a gate clause or makes some argument comparison false. Otherwise the [local implication](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/ShortRefutation.lean#L51-L57), by [soundness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/ShortRefutation/Calculus.lean#L98-L109), gives $Q_g≥P_g$. The offending argument assignment has already been excluded. This works also when both arguments refer to the same node.
* At the [output](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/ShortRefutation.lean#L59-L66) use just the empty target. The clauses give $T≤P_{\rm out}$ and $Q_{\rm out}≤T-1$, incompatible with the established comparison. For the [standard circuit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Circuit.lean#L87-L94), $0<T=2^{k+1}(w+3)<2^K$.
* At a leaf, take the conflicting axiom or earlier exclusion. To add each missing coordinate, use $x_i≥0$ or $-x_i≥-1$ and add. This takes at most $2d+1$ new lines on $d$ local bits. At a split, the child inequalities sum to $2a\cdot x≥2b-1$ where $a\cdot x≥b$ is the parent. Divide by two and round up. These are two ordinary steps. All coefficients stay within $[-2,2]$ and the right sides within $[-2d-1,2d+1]$.

A target on $t$ bits leaves at most $d-t$ bits to try. Across all at most $2^t$ targets at this node, there are at most $2^d$ leaves and at most as many splits. Thus the cost per node is at most $(2d+3)2^d$ lines. No global count of width-$d$ clauses enters.

## Counting the bits and nodes

From [the actual clauses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula.lean#L75-L102), these counts include both copies. Reused variables only decrease the count.

| Step | Maximum distinct bits |
|---|---:|
| Input | $2K$ |
| Sum | $6K+2(K+1)$ |
| Minimum or maximum | $6K+4K+4(K+1)+2$ |
| Output comparison | $6K+2(K+1)$ |

The largest count is $d=14K+6$. Each extremum uses six value words, four difference words, four carry vectors and two selector bits.

Write $W$ for the weight count. The [gate count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Formula.lean#L38-L46) is at most $3W$, so the number of steps including the last is at most $5W≤5(32wℓ)^{10}$ by the [size estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L96-L119). Since $K=k+2+⌈\log_2(w+3)⌉≤k+ℓ+3$, the Lean calculation gives

$$5(32wℓ)^{10}(2d+3)2^d ≤ 2^{14k+36ℓ+110} ≤ 2^{15k}$$

for $w≥9$. In particular, making the upper bound as precise as in the paper preserves the separation.

## Reproduction and scope

Use Lean 4.34.1, Python 3 and a checkout containing [the pinned revision](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). From this directory run

```sh
sh replay.sh "$SOURCE"
```

[The extractor](extract.py) reads the pinned [CNF](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L6-L30), [derivation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L7-L16), and [ordinary inference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CuttingPlanes.lean#L13-L47) declarations from Git. It drops the Mathlib extensionality attribute, writes `Int` for `ℤ` and generalizes the initial clause-to-line map to an arbitrary parameter. The proof therefore applies in particular to the source map. [The runner](replay.sh) rejects warnings and placeholders and compares [24 axiom reports](expected.log).

The checked implication starts with a schedule of local conflicts and produces a list of legal lines ending in a refutation with the claimed cost and number bounds. The circuit-specific schedule, the identification of falsified clause axioms and the use of the lower-bound theorem are written arguments. The replay does not rebuild the upstream separation proof.
