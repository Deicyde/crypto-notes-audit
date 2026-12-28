# Note 217 · Does the parity proof count the output as a bottom gate?

**It can, even with no unused gates.** The [circuit proof][count] applies [Corollary 4.1][cor] to an array indexed by **all** gates. Its [firstLayer][extract] replaces incoming gate outputs by zero. In the circuit below this adds one dependence on **every** input. The formal wire count is sound. The paper's bound holds even after discarding the extra entry, all unused gates and all linear dependencies among the changes of the remaining gates.

## A circuit at the boundary

For $n\ge4$ put $q=\lfloor n/2\rfloor$, $s=\sum_i x_i$. Take the $q$ bottom gates $f_r=[s\ge2r]$, $1\le r\le q$, and output

$$
\left[s-2\sum_r f_r\ge1\right].
$$

The score is $s\bmod 2$. Each gate matters at $s=2r$. Direct input wires are [allowed][model]. Substituting zeros for all the bottom outputs gives OR, so the formal array has $q+1$ entries sensitive to each bit although only $q$ bottom gates feed the output. At odd $n$, fixing a bit to both possible values gives thresholds at **every** level from 1 to $n-1$, each exactly once. Dropping even one of these [two restrictions per gate][both] uncovers edges.

## Check using only the actual predecessors

Merge repeated wires and constants in the output threshold. By the [depth check][extract] its gate inputs are genuine bottom gates. Write the score as an affine function of the bits plus a weighted sum of those gates. Fix $i$. On the other bits $y$ write

$$
D_i f(y)=f(1,y)-f(0,y)
$$

with the displayed bit in slot $i$. The score difference is a constant plus a linear combination of these differences. It has **strictly opposite signs** at adjacent $y$, even if a true output lands exactly on threshold, because the false output is strictly below it.

Take a basis of the gate differences modulo constants from the nonzero-weight predecessors. On every edge of the smaller cube some basis member must change. Thus one of its two restricted threshold functions changes. By the [edge bound][edge], the basis size is at least $(n-1)/(98\lceil\log_2(n-1)\rceil)$. Each basis member requires a separate wire from bit $i$. This proves the [gate and wire bounds][bounds] for arbitrary signs without charging any artificial entry.

## Can direct wires account for the whole saving?

For a sharper check suppose that after one common choice of input complements and individual gate complements the bottom functions are monotone. No restriction on the output weights is needed. On a maximal increasing chain of the other bits, each bottom difference is the indicator of an interval, possibly empty. Each of its two terms rises at most once. The score difference must change sign $n-1$ times, so at least $q$ bottom gates involve $i$. If there is no direct wire from $i$, extend the sequence by zero at both ends. Now at least $n+1$ changes are required, hence at least $q+1$ such gates. Thus the example attains both minima in this class, $q+1$ gates and $n(q+1)+q$ wires including the wires to the output.

For odd $n$ with just $q$ bottom gates, all $2q=n-1$ available changes are necessary on every chain. Consequently on each square exactly one of the two parallel edges in a given direction sees a bottom gate change, and exactly one gate changes on it. The count along a direction therefore alternates between zero and one with the parity of the other bits. The starting counts agree across directions, since summing the gate increments along both paths around a square gives the same total. The first count must be zero or a full chain would have $q+1$ increments. Each pair of consecutive weight layers $2r,2r+1$ is connected by edges between them, so all bottom gates are constant throughout that pair. Exactly one rises at each even threshold. This recovers the displayed gates up to order and complements.

[Python](layers.py) checks dimensions 4 through 10. At five bits a separate enumeration leaves only the displayed pair among 28,739,571 unordered monotone pairs with repeats, using the square condition. Run **python3 -B layers.py** and compare with [the log](layers.log). The general argument is by hand. The shared-orientation optimum is not claimed for arbitrary signs.

[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity/GatesAndWires.lean#L83-L105
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/parity.tex#L7-L17
[extract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity/GatesAndWires.lean#L17-L42
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L51-L62
[both]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity.lean#L35-L53
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity.lean#L15-L24
[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L46-L61
