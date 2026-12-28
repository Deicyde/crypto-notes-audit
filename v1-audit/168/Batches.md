# Note 168 · Four rounds suffice to see the difference

The [adaptive transcript test](Adaptive.md) does not need a long sequence of rounds. Under **either** set of [published parameters][params], four rounds with at most $n^2+m+2$ queries suffice to make the probability of reconstructing the entire Lean transcript from the same paper observations tend to zero. This includes the round theorem's $h=\Theta(n^\gamma)$ for every fixed $0<\gamma<1$. The cost is within that theorem's query cap eventually. For comparison, on polynomially many addresses chosen in advance the [fixed-query reconstruction][joint] succeeds with probability tending to one.

Use the same notation, count event, paired slots, and ideal level-one experiment as in [the first analysis](Adaptive.md). Read $B$ and $Y$ in rounds one and two. Instead of the deletion loop, the third round asks $n^2$ independent queries $Y\mathbin{\triangle} D$ where each element of $E=Y\setminus B$ enters $D$ independently with probability

$$
p=\tfrac14+\tfrac38\sqrt{\ln n/h}.
$$

For $j=3k/4$, seek one trial with first light block $j-1$ and another with first light block $j$. Both indices reach the cutoff. Their targets are the sets of ones through those blocks. The difference gives precisely the ones of block $j$. In round four start with those ones, add $h-1$ known ones in the tail and vary one zero position per query as before. All preceding blocks have at least $h$ ones of $Y$, so they are heavy. All printed responses in this strategy are invariant under the same $m/16$ swaps, including the unsuccessful trials.

## Why both target indices appear

Expose the ordered partition and strings after doing the following unconditional calculation. For a single trial, the count on a specified block is binomial with parameters $16h,p/4$ since each position independently belongs to $E$ with probability $1/4$. Its mean is $u=h+\tfrac32\sqrt{h\ln n}$. A lower-tail bound gives

$$
\Pr[\text{light}]\le e^{-(u-h)^2/(2u)}=n^{-9/8+o(1)}.
$$

Thus the expected **conditional** probability that any block is light, taking the expectation over the exposed data, is at most $k n^{-9/8+o(1)}=o(1)$. By Markov's inequality, with probability tending to one a fresh mask keeps all earlier blocks heavy with probability at least $1/2$. This does not assert that a typical trial hits a target.

Each target block has $r=4h+O(\sqrt h\,(\ln n)^{1/4})$ eligible positions with probability tending to one by Chebyshev. Conditional on this count and the exposed data, its new count is binomial with parameters $r,p$ and independent of all earlier block counts. Put $z=(h-1)/r$. The probability of exactly $h-1$ successes is

$$
\Theta(h^{-1/2})\exp(-rD(z\Vert p)),\qquad
D(z\Vert p)=z\ln(z/p)+(1-z)\ln((1-z)/(1-p)),
$$

by Stirling's formula, uniformly since $z,p\to1/4$. Here $z-p=(-3/8+o(1))\sqrt{\ln n/h}$. Taylor expansion at $p$ has zero linear term and second derivative $1/(p(1-p))$. Thus $rD=(3/2+o(1))\ln n$. For either parameter choice, the probability per trial of first light at the desired index is at least

$$
n^{-3/2-\gamma/2+o(1)},
$$

using $\gamma=0$ for the sequential parameters. The exponent is strictly above $-2$ for fixed $\gamma<1$. Independent masks conditional on the exposed data therefore hit both targets with probability tending to one. The unconditional rarity of a light block and the conditional lower bound on a particular block are compatible.

The [coupling error](Adaptive.md) with $n^2+m+2$ in place of $m+2$ still tends to zero. Thus reconstruction succeeds with probability at most $2^{-m/16}+o(1)$ even with the strategy's coins revealed. One can also fix the masks in advance by averaging the probability of count, marker and coupling failures. The swap bound is uniform in the masks. The [round lower bound][main] survives because reconstruction from the printed answers is never required by its predictor.

[Batch replay](batches.py) uses 2,048 masks at probability 0.40 on a small legal instance to exercise the four-round procedure. Switching all 16 pairs changes 32 terminal bits without changing the printed transcript. Its [log](batches.log) also gives illustrative floating-point exponents at the central eligible count for six larger lengths. The probability proof above uses the distribution of the actual counts. Run **python3 -B batches.py /path/to/crypto-notes** from this directory.

[joint]: ../../audit-dec27/joint168/README.md
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L49-L61
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L26-L40
