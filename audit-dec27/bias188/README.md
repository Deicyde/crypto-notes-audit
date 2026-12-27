# Note 188 · Can the bias and the ratio s/√n be fixed constants?

**Under Assumption 1.1, yes if the circuit exponent is fixed first. No positive window works against every polynomial exponent.** This distinction matters in the extension of Theorem 1.5. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/tex/intro.tex#L23-L33) and [formal theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Statements.lean#L21-L35) agree. We found no missing assumption. The order of the quantifiers is essential even when the only output is the planted set itself.

Write P ≥ 2 for the fixed hyperedge size. Given a uniformly random s-element set S, the signs of all P-element edges are conditionally independent, with mean θ inside S and zero elsewhere. [Success](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Definitions.lean#L21-L31) means outputting **all of S and nothing else**. The [law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Definitions.lean#L55-L64) uses one bit per unordered set of P distinct vertices. The circuit need not be uniform in the parameters.

## What the theorem implies

Under [Assumption 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/tex/intro.tex#L3-L7), the [extension after Theorem 5.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/tex/tensor-pca.tex#L41-L43), as [stated in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Statements.lean#L45-L50), is equivalent to the following conditional statement.

> Fix P and a polynomial gate exponent C. There are **one constant d > 0 and one starting dimension** such that at every larger n, simultaneously for all |θ| ≤ d and n^(1/3) ≤ s ≤ d√n, no circuit of at most n^C gates finds S with probability at least 0.95.

We may shrink d to at most one, so every bias in the window is defined by an ordinary probability. The window implies the original extension by eventual inclusion. Conversely, if no window exists, at each j choose an easy instance at some n ≥ j with |θ| and s/√n at most 1/(j+1). Choose one of these witnesses at each selected dimension. Even if dimensions coincide, the index of the chosen witness tends to infinity along the selected dimensions. Only finitely many dimensions arise from any finite prefix. Elsewhere use θ = 0 and s = ⌈n^(1/3)⌉. This gives a single pair of sequences satisfying the extension with infinitely many easy dimensions for the **same C**.

The [upstream proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Theorems/Hypergraphs.lean#L39-L65) also shows why C comes first. It asks for a [constant in the clique assumption](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Reduction/Asymptotics.lean#L17-L42) at an exponent depending on C. This is compatible with the [paper's discussion of constant bias](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/tex/limits.tex#L9-L11). A fixed window for each gate budget does not establish hardness at a single fixed bias against all polynomial budgets.

## Why the window cannot precede the budget

Here is a direct upper bound for the **same** circuit and output model, independent of Assumption 1.1. Fix rational constants 0 < θ,c < 1 and let s = ⌊c√n⌋. Polynomial-size deterministic circuits, with exponent allowed to depend on P, θ and c, find S with probability tending to one. Any proposed common d contains such a choice, even if each circuit exponent has its own starting dimension. This rules out the common-window hardness conclusion unconditionally. It does not disprove an implication whose premise remains conjectural. The example uses both parameters on the constant scale. It does not settle the case of fixed bias with s = o(√n).

The [source's degree test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Sanity/Hypergraphs.lean#L99-L105) addresses a different regime. The [unbounded-size search statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Sanity/Hypergraphs.lean#L217-L221) alone cannot resolve the polynomial gate question. We give the full argument below.

### 1. Use a constant number of guessed vertices

Enumerate disjoint sets W and T of sizes P−2 and t, for a sufficiently large constant t. When P = 2, W is empty. On vertices outside W use the sign of W ∪ {u,v} as the entry Xᵤᵥ of an undirected graph. Conditional on S, analyze just one correct guess W,T ⊆ S chosen solely from S. For this guess all distinct pairs give independent signs, of mean θ exactly on pairs inside S. Guessing succeeds deterministically by enumeration.

Keep a vertex v outside W ∪ T in U when the sum of its t signs to T is at least θt/2. Each false inclusion and each false exclusion has probability at most q = exp(−tθ²/8) by Hoeffding. Conditional on S the tests are independent over v. Choose q below 1/16 and small enough that

$$
3q\ln 9 < \theta^2 c^2/(8\cdot 100^2\cdot 64).
$$

With probability tending to one, |U| ≤ 3qn and |S ∩ U| ≥ 3s/4 by concentration, since t and P are fixed and s = o(n). No sign used to select U involves two vertices outside the guessed sets.

### 2. Estimate the direction without the vertex being classified

For each v outside W ∪ T, work on Uᵥ = U ∖ {v}. Let M be the symmetric sign matrix there, with zero diagonal, and let z indicate S ∩ Uᵥ. Write r = ‖z‖² ≥ s/2 and M = θzzᵀ + E. With high probability for **all** these v, ‖E‖ ≤ θs/100. Here the matrix norm is the operator norm.

To check this, put a Euclidean 1/4-net on the unit sphere of dimension |Uᵥ|, with at most 9^|Uᵥ| points by disjoint 1/8-balls. For each unit direction the centered quadratic form has summands with interval widths 4|xᵢxⱼ|, whose squared widths sum to at most 8. Its two-sided tail at h is at most 2 exp(−h²/4). The centered norm is at most twice the largest absolute net value, by comparing a maximizing unit vector to its nearest net point. The deterministic diagonal correction costs at most θ. With e = θs/100, the probability of exceeding e is at most 2·9^|Uᵥ| exp(−e²/64) eventually. The choice of q, s ≥ c√n/2 and a union bound over v suffice. All these estimates condition on S and the screening data.

Let ℓ = ⌈log₂ n⌉. Choose a column w of M^ℓ maximizing its squared norm, breaking ties by vertex order without looking at the signs used to classify v. The top eigenvalue λ₁ is at least θr−e ≥ 49θs/100 by testing z/√r. Every other eigenvalue has absolute value at most e by the quadratic form on the orthogonal complement of z and the lower bound M ≥ −eI. At least one column has norm ≥ λ₁^ℓ/√n by summing squared column norms. For the selected column the component orthogonal to the top eigenvector has norm at most e^ℓ. Thus u = w/‖w‖ has squared projection at least 1−n·49^(−2ℓ) ≥ 0.99 eventually. Its Rayleigh quotient is at least 0.99λ₁−0.01e and at most θ⟨z,u⟩²+e, so |⟨z,u⟩| ≥ √s/2.

### 3. Classify every vertex, then select one set

Declare v inside exactly when |∑ᵢ Xᵥᵢ uᵢ| ≥ θ√s/4, summing over Uᵥ. Include W and T automatically. If a guessed instance gives no nonzero column use a fixed default. Conditional on S, the screening and the matrix **for this v**, these sign entries are fresh. Their weighted sum has mean zero outside S and absolute mean at least θ√s/2 inside S on the good matrix event. Its fluctuation exceeds θ√s/8 with probability at most 2 exp(−θ²s/128). Sum these probabilities and the matrix failure probabilities over v. One must not condition on the estimates for all the other vertices when claiming independence. The designated correct guess yields S with probability tending to one.

Discard candidates of the wrong size. Among the rest, choose a set of maximum sum of its internal **original hyperedge signs**, with fixed defaults and tie-breaking. S is the unique maximum over all s-sets with high probability. Indeed a rival R replacing j vertices removes and adds the same number h of hyperedges. Counting incidences at the removed vertices gives h ≥ j·C(s−1,P−1)/P. The score difference has mean θh, with 2h independent sign terms after cancellation. Its chance of being nonpositive is at most exp(−θ²h/4). The sum over at most n^(2j) rivals at each j tends to zero. This simultaneous comparison allows the candidates to depend on the data.

There are at most n^(P−2+t) guesses. Each power column uses integer entries of O(log² n) bits. Compare squared scores by clearing the fixed rational denominators and multiplying by ‖w‖², so no real-valued circuit primitive is required. Fixed P, t and the polynomial number of operations on these integers give a polynomial number of fan-in-two Boolean gates. All output bits can be printed in the [original format](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Definitions.lean#L31-L46).

### How small must the window be?

The [circuit definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Bits.lean#L41-L55) permits any binary Boolean operation and constants. For $0<d\le1$ choose rational $\theta,c\in(d/2,d)$. The screening inequality then holds with $t=O(d^{-2}\log(2/d))$. Each guess needs only a polynomial number of Boolean gates with exponent bounded in terms of $P$ alone. The constant factor can depend on $d$ and is absorbed by one extra power of $n$ for large $n$. The same is true of selecting the best candidate by a running comparison of scores. Thus a window valid at exponent $C$ must satisfy $C\le A_P d^{-2}\log(2/d)$ for some constant $A_P$ independent of $C,d$. If $d\ge1/\sqrt C$ this bounds $d$ by $O_P(\sqrt{\log C/C})$, and otherwise the same bound is immediate. This is an upper bound on the possible radius, with no claim of a matching lower bound.

## Reproduction and scope

With Lean 4.34.1, Python 3.10 or later and absolute checkout paths, run

```sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build CliqueToHypergraph.Statements Shared.LinearAlgebra.GrowthTactic
lake env sh "$AUDIT/audit-dec27/bias188/replay.sh" "$SOURCE"
```

[Radius.lean](Radius.lean) checks the equivalence using the actual formal extension, and three scalar inequalities for the direction and threshold tests. It uses the extension as a premise in the forward direction. The [five axiom reports](expected.log) are checked by the [runner](replay.sh). [check.py](check.py) checks finite graph projections and score counts, toggles all signs at a held-out vertex in every five-vertex graph, verifies conditional means exactly, and compares exact binomial probabilities to numerical bounds. See [output](check.log). The spectral estimate, probability bounds and circuit implementation are written proofs. The runner does not rebuild the original reduction.
