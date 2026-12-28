# Note 160 · How often does the simulator have to read a large field element?

**The printed time bound in [Theorem 10.3(a)][theorem] survives.** One field element can take far more bits than a machine word. A legal path can also visit all $H$ phases. The reason the cost stays within budget is that the machine can descend through a product without evaluating its other factors.

## A bound from the circuit proof that cannot be assumed

Here $t$ is the normalized horizon. The constantly accepting processor below is correct at time zero, so it needs no enlargement of that horizon. Write $W=w+\log_2 t$ and use the paper’s [block dimensions][dimensions] and [RAM parameters][ram]. The [circuit leaf calculation][leaves] notes $L\le h$. For the RAM, take $t=2$, $w=\max(1,n)$ and one input bit per cell. These functions are constructible in linear time, the input fits, and a processor that always returns state 1 decides the full language. Here $H=2$, $h=4$, $b_0=1$, $m=8w$, and $u_0=20+6\lceil\log_2 w\rceil$. Already at $n=1$, $u=27$ and $L=\lceil\log_2(2u)\rceil=6$. The ratio $L/h$ is unbounded.

The RAM proof imports the [descent rules][rules]. Its own count needs only $L=O(W)$, which follows from $u=O(HW)$. Nor do the [interpolation][interpolation] and [degree][degree] arguments require $L\le h$. They use $D\le 2^u$, the block degree bound and distinct registers within each superblock. The [RAM proof][ram] supplies the first inequality separately.

## A path that uses every phase

Take $t(n)=\max(2,n)$, word length $w=\max(1,\lceil\log_2(n+1)\rceil)$ and one input bit per cell. Use the constant processor above, with read address, write address and written word all zero, and start and next state always 1. For $n=2^{4r}$, $r\ge1$, we have $H=2^r$, $h=H^2$ and $b_0=H^2$. The input fits since $2^w>n$.

Every [block polynomial][block] is the same constant block $A$ of repeated words 1 followed by padding. This holds even on arbitrary earlier variable assignments. All reads are from cell zero, which starts at zero and always receives zero. The sum of equality polynomials over all states is identically one, since at each bit the two factors for the two possible guesses add to one. Thus the first read is forced to zero, as are all subsequent reads. Summing over the guessed start state contributes one regardless of the previous block.

At the outer sum choose $\tau=0$ and $\mu_v=1$ for every block. Each [register update][update] adds the same packed $A$ in characteristic two. As $H$ is even, every final register is zero and every register just before the last phase contains the packed $A$. Unpacking gives output bit one. All factors in the final product equal one, so the term is genuinely nonzero.

Follow a factor $1+r_H$ for a coordinate where the packed block has bit one. Use zero multi-indices throughout the product splits. In the [coordinate equations][coords], choose $q=p$ at each register sum. The corresponding scalar multiplication matrix entry equals one. Descend through the other factor to $z_v$, and choose its first summand, the previous register. This is allowed for both values of the claim bit. The claim alternates each phase and reaches a correct zero at $r_0$. The path uses exactly $H$ phases.

For this family $u=\Theta(H\log t)$ and the tape of all $\mu_v$ has $2hu=\Theta(t^{3/4}\log t)$ bits. A full scan of that tape in every phase would cost $\Theta(t\log t)$, exceeding the claimed bound for every fixed exponent. **The rules do not perform those scans.**

## Charging the actual operations

* The [outer sum][outer] writes and validates the $2hu+R$ bits once. It uses the inverses $\mu_v$ as the indices themselves. No inversion has to be computed. Below that sum $\mu_v$ occurs only in a matrix entry. Selecting that factor ends the path. Selecting its sibling requires no access to the matrix entry. The same holds for the initial register tape at $r_0$.
* Each of the three multi-indices has $hL=O(H^2W)$ bits. The [RAM products][paths] require at most $\lceil\log_2(b_0+1)\rceil+\lceil\log_2 t'\rceil+\lceil\log_2 w\rceil$ splits within a phase. This is $O(W)$. No coordinate table of the tensor algebra is materialized. Every return from a previous block through $y$ goes to a lower superblock index, even when that previous block is in the current superblock.
* The [explicit basis formulas][basis] compute a requested coefficient at a leaf. A multiplication coefficient takes a scan of the multi-indices. The trace terms use $u$ doublings modulo $3u$ on $O(L)$-bit residues. A division matrix entry requires at most one scan of the inverse tape and $2u$ coefficient terms. Even charging polynomial time in $W$ per bit, the leaf costs $O(H^3\operatorname{poly}(W))$. After initialization, access to the original input occurs only at a terminal initial-memory query. Moving to the selected cell takes $O(n+W)$ steps with a binary countdown, since the total length of the borrow chains over $n$ decrements is $O(n)$.
* The word operations take $O(b_0)$ calls per phase. The [verification branch][verify] for a guessed map value ends the path. Its polynomial exponent depends only on the fixed generator. No circuit descriptor is called in the RAM block.

This gives $O(n+H^3\operatorname{poly}(W))$ on **every** path, including paths with false guesses. Since $H\le2t^{1/4}$, no additional hypothesis on the relative growth of the time and word length is needed.

[phases.py](phases.py) checks the parameter bounds and the selected path on five lengths through $2^{20}$. It computes the packed block and verifies the output by the [trace-dual basis][dual]. It uses the constant form of the block polynomial derived above. The path count and general proof are written arguments. The script does not simulate the full alternating machine or check a Lean proof. Compare [phases.log](phases.log) with `python3 -I -B phases.py`.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L33-L40
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L46-L51
[leaves]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/alternating.tex#L147-L165
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/alternating.tex#L124-L145
[interpolation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/identity.tex#L138-L155
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/identity.tex#L119-L133
[block]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L75-L106
[update]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/formula.tex#L18-L29
[coords]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/formula.tex#L47-L68
[outer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/alternating.tex#L92-L96
[paths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L118-L130
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/alternating.tex#L78-L88
[verify]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L111-L116
[dimensions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/identity.tex#L7-L17
[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/alternating.tex#L61-L75
