# Note 220 · What survives after the coin is discarded?

**With two spares and a one-bit string, the two coins disagree one time in three.** Even after discarding all labels, one measurement has probability $1/12$ on the actual output and zero on the ideal matching output. Repeating this comparison on 100 independent pairs gives an event whose probabilities differ by more than $5{,}999/6{,}000$.

This is a correction to a finite, literal reading of [the motivating example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L58). Its approximation works as the number of bits per string grows. The [formal proof explicitly excludes the example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/README.md#L43-L51). The paper also [disclaims closeness of the states](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/sample.tex#L39-L50). The 28-system inequality survives this check.

## The count

In [the hidden-coin setup](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L9-L13), a fair coin chooses the computational or Hadamard basis. All systems in that sample encode the same uniform $m$-bit string in that basis. Take two independent samples, with $d=2^m$, $m\ge1$. [Gluing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L23-L29) compares $t\ge1$ spare pairs. For encoded vectors $u,w$ the weight multiplier is $|\langle w,u\rangle|^{2t}$. Use purifying registers that record the sampled labels in an orthogonal basis. The two label registers keep the alternatives orthogonal, so the squared amplitudes give the following weights up to a common factor.

| Labels | Ordered pairs | Weight per pair |
|---|---:|---:|
| Same coin and same string | $2d$ | 1 |
| Same coin and different strings | $2d(d-1)$ | 0 |
| Different coins | $2d^2$ | $d^{-t}$ |

After normalization the probability of different coins is

$$
q=\frac{2d^2 d^{-t}}{2d+2d^2d^{-t}}=\frac{1}{1+d^{t-1}}.
$$

The paper gives the weights and then says the two halves “almost surely” match with two spares. In probability theory that means probability one. The exact probability is $d/(d+1)$. It tends to one as $m$ grows but is below one at every finite length. For one bit it is $2/3$. The same paragraph correctly gives half the weight to unrelated strings for a single spare.

## An observable discrepancy without labels

Keep one original system from each sample and trace out everything else. The example uses real basis vectors, so conjugating the second one has no effect. Define $Z$ as the projector onto the span of the $d$ vectors $|xx\rangle$ in the computational basis. Define $X$ similarly in the Hadamard basis. Conditioned on matching labels, the retained state is $\sigma=(Z+X)/(2d)$. For different bases the strings are independent and uniform, giving the maximally mixed state. Hence the actual pair is

$$
\rho=(1-q)\sigma+qI/d^2 .
$$

Every overlap between a matching computational pair and a matching Hadamard pair is $1/d$, since the two signs multiply to one. This overlap matrix has rank one and its sole nonzero singular value is 1. Equivalently, the uniform sum of the pairs is the same in either basis, and the two remaining spans are orthogonal to each other. Thus $Z$ and $X$ commute and share exactly one dimension. Their union of spans has dimension $2d-1$.

Measure the projector onto its orthogonal complement, $E=I-Z-X+ZX$. Its probability on $\sigma$ is zero. On $\rho$ the probability is exactly

$$
\delta=q\frac{(d-1)^2}{d^2}.
$$

This is also the trace distance $\|\rho-\sigma\|_1/2$. On the common span and the two exclusive spans the nonzero eigenvalues of $\sigma$ are $1/d$ and $1/(2d)$, all at least $1/d^2$. Hence every positive eigenvalue of $\rho-\sigma$ lies in the complement measured by $E$, and their sum is $\delta$.

For one bit the test is projection onto $(|01\rangle-|10\rangle)/\sqrt2$. With two spares the actual spectrum is $(5/12,1/4,1/4,1/12)$ and the matching spectrum is $(1/2,1/4,1/4,0)$. The discrepancy is visible without access to the discarded coin, string or purifying registers.

## Repeating the experiment

For $N$ independent uses of this **unmodified** example, measure $E$ on each retained pair and accept if any measurement succeeds. Under perfect matching this is impossible. On the actual output it has probability $1-(1-\delta)^N$. Conversely the mixture expansion has weight $(1-q)^N$ on the all-matched state. Thus

$$
1-(1-\delta)^N\le \tfrac12\|\rho^{\otimes N}-\sigma^{\otimes N}\|_1\le 1-(1-q)^N .
$$

Since $q/4\le\delta\le q$, the distance tends to zero **exactly when** $N/(1+d^{t-1})\to0$. The upper bound is at most $Nq$, and the lower bound is at least $1-\exp(-Nq/4)$. At fixed $m,t$ the distance instead tends to one. For $m=1,t=2,N=100$ the test succeeds with probability $1-(11/12)^{100}>5999/6000$.

One long string controlled by one coin and many independent short strings controlled by separate coins are different experiments. This calculation concerns the second one. It does not analyze additional [typical projections and tests](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L74-L92) used later in the paper.

## Consequence for the theorem

The [approximate copy lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/sample.tex#L37-L50) controls normalized entropies and conditional mutual information. It never requires the two retained states above to approach each other in trace distance. The [full audit](Entropy.md) follows those hypotheses through the 28-system result, including its independence witness. It also solves the different problem of optimally guessing a single [hidden coin from several systems](Entropy.md#the-hidden-coin-can-be-inferred-only-approximately).

In the other direction, [tracking the proof losses](Losses.md) reduces the sufficient penalty coefficient from 100,000 to $1111/2$ under the same hypotheses. This is a separate mathematical deduction, with no claim of optimality. The counterexample to exact matching has no role in that derivation.

A precise replacement for the example is “With two spares, the halves have the same coin and string with probability $2^m/(2^m+1)$.”

## Reproduction

Run `bash check.sh` from this directory or the unpacked archive with Python 3.11 or later and Lean 4.34.1 through elan. The script verifies checksums and compares all three outputs.

* [Exact density matrices](hidden_coin.py) · [output](hidden_coin.log). Direct rational calculations form the retained state from the labeled alternatives and test the two projectors, the joint support, the one-bit spectrum and the 100-pair inequality.
* [Standalone Lean checks](Coin.lean) · [axiom report](Coin.log). These prove the cleared weight identity, codimension arithmetic, one-bit inner products, the 100-pair inequality and two penalty calculations.
* [Integer certificate verifier](verify.py) · [data](tables.txt) · [output](verify.log). These cover the entropy inequalities in the finite relaxation and the first coefficient calculation. See [the scope of that certificate](Entropy.md#reproduction).

The matrix argument and the two entropy reports are written proofs. We did not rebuild the full upstream Lean project or formalize those general arguments end to end.
