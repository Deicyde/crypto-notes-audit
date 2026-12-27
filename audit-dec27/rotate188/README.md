# Note 188 · Would weaker success or different binary rounding evade Theorem 1.3?

**No gap found.** [Theorem 1.3 in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/tex/intro.tex#L11-L19) and [the Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Statements.lean#L17-L32) use success at least 0.95 and absolute cosine at least 0.9. In fact, under the same [planted clique assumption](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Definitions.lean#L44-L53), at strengths $o(n^{P/4})$ the chance of attaining **any fixed positive cosine** must tend to zero for every polynomial gate budget. The same is true of a suitable constant times $n^{-1/4}$. This is a written consequence of the full theorem, supported by finite checks. It is not a new defect or an unconditional hardness result.

## A uniform bound

Fix the tensor order $P≥3$, a gate exponent $C$ and any $a>0$. Put $S=n^{P/4}$. There is an integer $K≥1$ such that, for all sufficiently large $n$, **all** strengths $λ≥0$ and all circuits with gate and digit budgets at most $n^C$,

$$
\Pr\{z\ne 0,\ |\langle x,z\rangle|≥ K n^{-1/4}\|z\|_2\}
\ <\ \max\{n^{-a},\ Kλ^2/S^2\}.
$$

Here $x$ and $z$ are the hidden vector and the circuit output. For instance, at $λ=n^{P/4-δ}$ with fixed $δ>0$ the probability is $O(n^{-2δ})$ by choosing $a=2δ$. The constant K can depend on P, C and a. This estimate says nothing useful if the right side exceeds one. It does not exclude rarer success or arbitrarily small correlations. At higher strengths the source [constructs polynomial circuits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Sanity/Unfolding.lean#L605-L609), consistent with this calculation.

## Reading the definitions

* The [observation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Definitions.lean#L66-L91) uses **all ordered tuples**, including repetitions. The [noise law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Gaussian/Definitions.lean#L22-L37) draws independent standard Gaussians. The uniform vector is an independent normalized Gaussian, which has unit length almost surely for $n>0$. There is no missing normalization of the proposed answer. The inequality scales by its Euclidean norm and excludes zero, including a vector of signed zeroes.
* [Boolean circuits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Bits.lean#L32-L55) count binary gates. A width W permits a sign and W binary places on each side of the point. Keeping the low $2W$ bits of $\lfloor |t|2^W\rfloor$ wraps large magnitudes. For example, at W = 2 both 0.25 and 4.25 have magnitude bits 0001. This is a window of digits, and the source [proves exact cropping and zero padding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Sanity/Numerals.lean#L50-L81) even on overflow. Neither an input promise that all observations fit nor a claim that low-precision rounding is always harmless is needed.
* Width zero cannot produce a nonzero answer, as [handled in Theorem 5.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Theorems/TensorPca.lean#L16-L26). In dimension one a fixed nonzero answer works even with no signal, since the absolute cosine is one. The source [zero-signal check](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Sanity/Tensors.lean#L144-L150) starts at dimension two. All the hardness claims here are eventual.
* [The proof of Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Theorems/TensorPca.lean#L50-L73) applies the quantitative theorem with a **fixed** small parameter for each circuit exponent. The [paper's proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/tex/tensor-pca.tex#L39-L41) instead takes a slowly decreasing parameter. Both allow an arbitrary function of the dimension as the strength. We use exactly this quantifier. There is no assumption that one algorithm has to generate the circuits.

## Suppose the bound fails

For each integer $j≥1$ choose a failure at a strictly increasing dimension $n_j$ with $K=j$. At this dimension abbreviate $n=n_j$. Let p be its actual success at absolute cosine $j n^{-1/4}$. Then

$$p≥n^{-a},\qquad λ^2≤p S^2/j.$$

The cosine threshold is at most one since p is positive. Set

$$r=\lceil100/p\rceil,\qquad B=S/\sqrt j,\qquad Λ=\sqrt{rλ^2+B^2}.$$

Thus $r≤101n^a$ and $Λ^2≤102S^2/j$. Use strength Λ at these dimensions and zero elsewhere. This is one nonnegative function in $o(n^{P/4})$. It suffices to obtain size $n^D$ circuits, for one fixed D, solving the original 0.9-cosine task at strength Λ with probability at least 0.95 at these arbitrarily late dimensions. No circuits are required at the intervening dimensions.

### Independent trials from one stronger observation

Take the given tensor at strength Λ and r independent standard Gaussian tensors with zero mean. Mix these $r+1$ arrays by an orthogonal matrix on the **copy index**, the same at every entry. Its first column is $w=(λ,\ldots,λ,B)/Λ$. For example, use the reflection $I-(e_0-w)(e_0-w)^T/(1-w_0)$, well-defined since $B>0$. Given x, this produces r independent observations of strength λ and an independent observation of strength B for checking answers. The means follow from the first column and the noises stay independent by orthogonality and Gaussianity.

Independently for each trial choose a uniform orthogonal rotation U and apply it to **all P modes** of that trial. Conditional on a fixed unit x, the new hidden vector Ux is [uniform on the sphere](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Tensor/Rotations.lean#L50-L61), independently of the rotated noise. Run the proposed circuit and undo U on its answer. The [source rotation identities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Tensor/WorstCase.lean#L76-L103) apply to any cosine threshold. These trials have success p independently even conditional on x. This last condition is why simply repeating on independent noise with the same x would not suffice. The probability all miss is at most

$$(1-p)^r≤1/(1+rp)≤1/101.$$

### Which trial worked?

Ignore zero answers. For each remaining answer let u be its unit direction after undoing the rotation. Use the observation of strength B, held out from all trials. Contract its last $P-2$ indices against u and symmetrize the resulting matrix by averaging it with its transpose. The result is

$$H=βxx^T+E,\qquad β=B\langle x,u\rangle^{P-2}.$$

For any good trial,

$$|β|≥(S/\sqrt j)(j n^{-1/4})^{P-2}=j^{P-5/2}\sqrt n≥\sqrt{jn}.$$

Conditional on x, the r ideal training observations and their rotations only, before symmetrization the noise matrix has independent standard Gaussian entries. Each entry uses a separate tensor slice and the squared coefficients sum to $\|u\|^{2(P-2)}=1$. For a fixed unit vector v, $v^TEv$ is standard Gaussian. A maximal $1/4$-separated set on the unit sphere is a net of at most $9^n$ points, by comparing disjoint radius-$1/8$ balls with the radius-$9/8$ ball. The largest absolute quadratic form on this net is at least half the operator norm, by approximating a maximizing unit vector and expanding the difference in two terms. Thus the chance **any** noise norm exceeds $8\sqrt n$ is at most $2r9^n e^{-8n}=o(1)$. The different candidates' noise matrices need not be independent.

Allow for finite arithmetic by using a symmetric matrix $\widetilde H$ within operator distance $\sqrt n$ of H for each trial. On the good event write $\widetilde H=βxx^T+F$ with $\|F\|≤D_0=10\sqrt n$. Starting from every basis vector of every such matrix, form $d=\lceil\log_2 n\rceil$ successive matrix powers applied to the vector. Across all steps with nonzero starting vector v, select a step of largest ratio $\|\widetilde H v\|/\|v\|$. Return the **image** of that step. If there is no step, return zero.

For a good trial, $\|\widetilde H\|≥|β|-D_0>2R$ eventually, with $R=21D_0$. By symmetry $\|\widetilde H^d\|=\|\widetilde H\|^d$. Some column therefore has norm at least $\|\widetilde H\|^d/\sqrt n>R^d$, using the Frobenius norm bound and $2^d≥n$. If every step grew by at most R, no column could do this. For the winner $y=\widetilde H v$ we have $\|y\|>R\|v\|$. The signal part is parallel to x, possibly with either sign. Two triangle inequalities give

$$|\langle x,y\rangle|≥\|y\|-2D_0\|v\|>0.9\|y\|.$$

This is a single selection using only the observations. It never tests a candidate against the unknown x.

## The precision and circuit cost cannot be omitted

The [paper's own rotation step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/tex/tensor-pca.tex#L32-L36) uses an extra margin before passing a rounded observation to the solver. Here there are polynomially many trials and the rotations will be fixed **after** bounding the total error.

1. All arrays and auxiliary random choices have polynomially many entries since P, C and a are fixed. Their magnitudes, including all trial and checking observations, are bounded by a fixed polynomial except with probability $o(1)$, by the Gaussian tail bound and the polynomial bounds on the means. Use a fixed polynomial cutoff, clamping the auxiliary Gaussian draws on the exceptional event. Approximate the orthogonal coefficients, extra Gaussian entries and the original observation to $L=2W+3n$ fractional bits, with L integer bits as well. The new circuit can read this precision by increasing its polynomial budget. On the bounded event the input is in range, so its [fixed-point error](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Sanity/Numerals.lean#L20-L37) is at most $2^{-L}$. Dyadic sums and products are evaluated exactly with extra internal bits. Forming each rotated observation is a sum of polynomially many products of bounded degree and polynomial magnitude. Its error is at most $\operatorname{poly}(n)2^{-L}<2^{-W-n}$ eventually.
2. Conditional on x and the rotations alone, each exact rotated training entry has variance one and a Gaussian density bounded by one. In the bounded range there are at most $\operatorname{poly}(n)2^W$ digit boundaries per entry, including zero. The probability of approaching any one within $2^{-W-n}$, summed over all boundaries and entries, is $o(1)$. Thus **all** solver input bits agree with the ideal experiment except with probability $o(1)$. This reasoning also works with nearest rounding or saturation at the input rails. Those rules move or remove grid boundaries. There is no need to assume that two different rounding conventions agree on the same tensor. Each convention can be simulated separately from the more precise observation.
3. On a nonzero solver output, first shift by an exact power of two to put the largest coordinate magnitude in $[1,2)$. The shift uses the leading nonzero bit and costs at most W places in either direction. Apply the approximate inverse rotation using the transpose of the rounded matrix, obtaining a dyadic vector h. Before rounding the rotation, the rotated vector had norm between 1 and $2\sqrt n$. Its change is at most $\operatorname{poly}(n)2^{-L}$. Therefore $h/\|h\|$ differs from the ideal direction by at most twice that error for large n, by the reverse triangle inequality. Contracting the approximate checking array against this normalized direction and symmetrizing gives $\widetilde H$. Since there are polynomially many bounded summands of fixed degree, its operator error is $\operatorname{poly}(n)2^{-L}<\sqrt n$. The probabilistic bound above used **ideal** candidates, before any numerical errors that might couple the arrays.
4. Normalization is only for the proof. Compute $M=\|h\|^{P-2}\widetilde H$ directly by contracting against h. This is dyadic. Form powers of M instead, with the same directions when nonzero. Compare squared ratios $\|Mv\|^2/(\|v\|^2\|h\|^{2(P-2)})$ by exact cross multiplication, using a fixed tie rule, and return the winning unnormalized dyadic image. If a malformed arithmetic case occurs off the bounded event, assign a default answer. Matrix powers use $O(\log n)$ multiplications by M, so both integer and fractional bit lengths are $O((L+\log n)\log n)$ with constants depending on fixed parameters. Fixed-length binary arithmetic, comparisons and selection have polynomial gate cost. The input and answer widths and gate count therefore fit some common $n^D$ independent of j. Padding a signed dyadic with zeroes and projecting the input window are free.

All misses cost at most $1/101$, and the noise and arithmetic failure probabilities are each eventually below $1/100$. The resulting average success exceeds 0.95. Fix the auxiliary draws and rotations by averaging, separately at each dimension, retaining only their finite binary constants in the circuit. This contradicts Theorem 1.3 on the selected sequence and proves the uniform bound. In particular these changes of precision convention cannot weaken the asymptotic hardness conclusion at the original success and overlap. This does not give a size-preserving conversion at a fixed W or assert the same constants for [Theorem 5.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000188-planted-clique-to-tensor-pca/lean/CliqueToHypergraph/Statements.lean#L37-L44).

## Reproduction and scope

From the audit checkout with Lean 4.34.1 via elan and Python 3.10 or later, run

```sh
sh audit-dec27/rotate188/replay.sh
```

* [Algebra.lean](Algebra.lean) checks the reflection identities and factorization of the ordered contractions, including the sum of squares of the coefficients, on exact rationals.
* [Bounds.lean](Bounds.lean) checks the miss and strength bounds, the growth step, the overlap inequality, the power and endpoint arithmetic, the probability margin and the digit-window calculation. Its ordered scalar checks are over rationals. The corresponding real inequalities are justified in the written argument.
* [Uniform.lean](Uniform.lean) checks the diagonal choice of one diverging index with arbitrarily late failures, and the finite implication obtained by taking p equal to the actual success.
* [check.py](check.py) tests exact rational splittings, contractions and power selection, and all 147,456 digit-window cases in a small integer grid. See [calculation output](check.log), [23 dependency reports](expected.log) and the [runner](replay.sh).

These checks are standalone. The source definitions and proof were reviewed directly. The full result, including the Gaussian laws, matrix norm estimates, real-valued asymptotics and construction of polynomial circuits, is a written argument. The replay does not import the original project or machine-check those steps.
