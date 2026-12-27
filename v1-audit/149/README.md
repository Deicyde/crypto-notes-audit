# Note 149 · Inner product with parities at the inputs

**Verdict.** The [paper’s Theorem 1.2][paper] follows in its stated circuit model from the [formal claims][claims]. We found no missing main-theorem case. The difference in NOT costs is real and [disclosed][readme]. Testing the two models at small depths gives the same optimal depth-one advantage and matching depth-two examples with no NOT gates.

## What the proof counts

* [Inputs and advantage][definitions] use one uniform assignment to the two halves of the input. All [affine tests][affine] on their **joint** bits are available, constants included. The circuit only has to work on the vectors of answers these assignments produce. Replacing these answers by independent random bits would change the experiment. The [proof for parities][split] splits each affine test as a sum of one affine function per half, with the offset on one side. This keeps every joint parity.
* [Lean gates][gates] allow signs on both arguments and results. The [explicit translation][translate] tracks signs on wires, including shared outputs, and absorbs a final NOT. It fits every paper circuit of depth at most $h\ge1$ into the same size and depth budgets. This translation is a separate check in Examples. The formal lower bounds already apply to the larger model. In the other direction, each gate needs at most one shared complementary output to restore paid NOTs at polynomial cost. For the [parity count][few], a basis of the augmented affine equations includes any inconsistency. At most $s(n+1)+1$ input tests suffice, including a possible direct output. This gives the [class inclusion][inclusion].
* The [language proof][language] rejects odd lengths and recovers the original function at every length $2m$. Eventually $(2m)^k\le m^{k+1}$. These even lengths alone rule out membership. For the related [one-parity-per-path claim][paths], remove unreachable gates and absorb NOTs into wire signs. The [all-gate depth][depth] then costs at most one extra level for parity, still constant. The [formal path condition][one] checks comparable gates, allowing different heights on different branches. The [proof][pathproof] quantifies over every fixed depth and polynomial exponent.

## Quantifiers and constants

**(a)** The [finite estimate][size] at depth $d+1$ with $d\ge1$, $\ell\ge3$ and size at most $2^\ell$ gives $m\le(10\ell)^{4d}$. The intermediate inequality $1/2\le1/4+w/\sqrt{2m}$ gives $m\le8w^2$. With $w=3(10\ell^2)^d$, the constant 72 fits under $100^d$. For $x=m^{1/(4d)}\ge60$, the choice $\ell=\lceil x/20\rceil$ meets the cutoff and $10\ell<x$. Taking $d=h$ uses one spare level. Taking $d=h-1$ gives the [sharper exponent][limits] for $h\ge2$.

**(b) and (c)** [Lean chooses][small] $\ell=\lfloor m^{1/(4h+1)}/100\rfloor$ before the circuit. Once the root reaches 100, the floor is at least the root divided by 200. In (c) every fixed $\beta<1/3$ works eventually for **all** eligible circuits. For fixed $h,k$, take increasing thresholds for $\beta_j=1/3-1/j$ and use $\beta_j$ until the next threshold. This yields the paper’s $1/3-o(1)$ uniformly within the size and depth budgets. Neither statement promises the endpoint $1/3$. The [majority argument][vote] explicitly includes the bias of a constant voter. Ties go to zero. Appending a true vote for even electorates implements ties to one, within a larger polynomial budget.

## Exact checks on the model

Write $N=2^m$, $m\ge1$, $Q=x\cdot y$ over $\mathbb F_2$ and $H=(-1)^Q$. Summing over $y$ gives the unnormalized character sums $N(-1)^{a\cdot b}$ at frequency $(a,b)$.

**Depth one.** The acceptance set is an affine flat $S$ or its complement, allowing constants. Its advantage is $|N-2G|/(2N^2)$ for $G=\sum_S H$. For a nonempty flat, averaging the character sums with the signs of the coset gives $-N<G\le N$ since the trivial term is positive. Also $G$ is zero or a signed power of two. Indeed, square the sum on $S=z+U$ and group pairs by difference $u\in U$. Summation cancels unless $u$ lies in the radical of the polar form on $U$. There the remaining signs $(-1)^{Q(z+u)+Q(z)}$ form a character, so the square is zero or $|U|$ times the radical’s size. Hence $G\ge-N/2$. The exact best advantage is $1/N$, attained by the single AND $x_1y_1$. A direct affine output gives only $1/(2N)$. This checks the factor of two in the advantage and explains why (a) at depth one has no exact circuits for $m\ge2$.

**Depth two.** For $m\ge2$, view the top gate as an OR covering either the ones or the zeros, using De Morgan’s law. Every nonempty term must be monochromatic. A zero flat has at most $N$ points and a one flat at most $N/2$, by the same sums. A nonconstant affine literal or a nonempty complement of a proper flat contains a hyperplane, too large in either case. Thus every distinct useful term requires a bottom gate. There are $N(N+1)/2$ zeros and $N(N-1)/2$ ones. Covering either side takes at least $N/2+1$ bottom gates, hence $N/2+2$ gates in total.

For an explicit check of attainability at even $m$, identify one half with $V=\mathbb F_{2^{m-1}}\oplus\mathbb F_2$ and the other with its dual. For each field element $t$ use the graph of the map $z\mapsto B_t(z,\cdot)$, where $T$ is the field trace and

$$
B_t((x,u),(y,v))=T(t^2xy)+T(tx)T(ty)+uT(ty)+vT(tx).
$$

The diagonal vanishes since $T(w^2)=T(w)$. For $s\ne t$, a kernel vector of $B_t+B_s$ satisfies $T(cx)=0$ for $c=t+s$, then $cx=T(tx)+u$ by nondegeneracy of the trace pairing. This lies in the binary field, where the trace is identity since $m-1$ is odd. Thus $x=u=0$. The graphs and the vertical flat meet only at zero. Together they contain $1+(N/2+1)(N-1)$ points, all the zeros. One OR of violated linear equations per flat followed by one AND computes $Q$ with exactly the above gate count in both conventions.

[Run the check](flats.py) with Python 3.10+ using `python3 flats.py`. The [recorded output](flats.log) covers every nonempty affine flat for $m=1,2,3$ and every input to the displayed circuits for $m=2,4,6$. These are independent mathematical and finite checks of the definitions. No Lean rebuild or independent replay of the asymptotic proof was performed.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/intro.tex#L7-L30
[claims]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Statements.lean#L15-L39
[readme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/README.md#L26-L34
[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Definitions.lean#L28-L73
[affine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Examples.lean#L19-L21
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/ExplicitBounds.lean#L64-L75
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L109-L123
[translate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Examples.lean#L35-L83
[few]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Classes.lean#L23-L62
[inclusion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Classes.lean#L106-L115
[language]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Classes.lean#L131-L172
[paths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/corollaries.tex#L29-L37
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L55-L82
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Definitions.lean#L132-L135
[pathproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/Corollaries/Layers.lean#L179-L198
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/SizeBounds.lean#L26-L68
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/tex/limits.tex#L18
[small]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/SmallAdvantage.lean#L15-L36
[vote]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/SmallAdvantage.lean#L61-L96
