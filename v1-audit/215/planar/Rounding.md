# Note 215 · How much slack does rounding allow?

**Corollary 1.5 holds at both endpoints of the rounding interval.** The [odd-cut theorem][odd] supplies more than enough slack. If one lowers the odd girth from $4k+3$ to the conjectured $4k+1$, the same argument still proves the conclusion when **every simple cycle has length at most $10k+2$**. At length $10k+3$ a genuine planar example defeats every rounding that preserves the order across each edge. It still admits the desired homomorphism.

We also realize the [previously numerical cut obstruction](../../../proof-scope/Odd215.md) on a planar regular graph. These examples test whether one can reuse a particular witness. They do not disprove the [odd-girth conjecture][claim].

## The exact threshold without planarity

Write $m=2k+1$ with $k\ge1$. Suppose a finite simple graph has a real potential $x$ satisfying

$$
1\le |x(u)-x(v)|\le 1+e
$$

on every edge. At $e=1/k$ the [Lean map][floor] doubles $\lfloor kx\rfloor$ modulo $m$. The absolute floor differences are $k$ or $k+1$, even with negative potentials and equality at the endpoints. Doubling turns either step into a neighbor step on the cycle. This agrees with the [paper][paper], which uses a relabelled cycle. Conversely, multiply any cycle map by $k$ modulo $m$, take representatives from $0$ to $m-1$ and divide by $k$. This gives exactly such a potential. Applying the doubled floor recovers the reflected map since $2k=-1$ modulo $m$. Starting with $-k$ in place of $k$ recovers the original map.

For $e>1/k$ define

$$
d=\left\lceil\frac{e}{ke-1}\right\rceil,\qquad
b=\left\lceil\frac d e\right\rceil,\qquad p=2b+d .
$$

The smallest possible order of a graph with this potential and **no** map to $C_m$ is $p$. In fact a graph without such a map must have a simple cycle of length at least $p$.

To see the obstruction, direct every edge from lower to higher potential. Seek integer labels $z$ with $k\le z(v)-z(u)\le k+1$ on each directed edge $uv$. Doubling these labels modulo $m$ gives the desired map. Represent the bounds by arcs $uv$ of weight $k+1$ and $vu$ of weight $-k$. Without a negative directed cycle, distances from a new source with zero arcs to all vertices give integer labels satisfying the bounds. Indeed removing a repeated-vertex segment of nonnegative cost never raises the cost of a walk, so minima are attained among simple paths.

A negative closed walk contains a negative simple directed cycle by splitting at repetitions. The two arcs over a single edge have total weight one, and there are no loops. The vertices of this directed cycle therefore form a simple cycle in the original graph. Let $a$ count descending steps and $b'$ ascending steps. Telescoping the potential around it gives

$$
ak>b'(k+1),\qquad a\le(1+e)b'.
$$

Thus for $d'=a-b'$ one has $d'/e\le b'\le kd'-1$. This forces $d'\ge d$, $b'\ge b$ and length at least $p$.

For equality, on residues $0,\ldots,p-1$ join pairs whose absolute difference lies in $[b,p-b]$. The potential $j/b$ meets the bound. Any independent set has size at most $b$. Translate one member to zero. The other candidates come in adjacent pairs $i,i-b\pmod p$ for $1\le i<b$. Pulling back the $m$ cyclic translates of an independent $k$-set in $C_m$ would give $kp\le mb$, contrary to $kd>b$. This proves sharpness for existence over unrestricted graphs, without asserting planarity for this example.

## Strictness at the next odd girth

At odd girth $4k+3$ the [dual][dual] gives a potential with $e<4/(4k+1)<1/k$. At odd girth $4k+1$ we get $e<4/(4k-1)$. A negative cycle would now require

$$
(k-1/4)d'< b'\le kd'-1.
$$

Thus $d'\ge5$ and $b'\ge5k-1$, proving the $10k+2$ guarantee. Replacing the strict bound by a weak one would allow $d'=4$, $b'=4k-1$ and length $8k+2$.

Here is a sharp stress test for the strict bound. Take nine internally disjoint paths between the same endpoints. Their lengths are $m,8k+2$ and seven copies of $2k$. Draw them side by side. Every simple cycle uses two paths. The odd girth is $4k+1$ and the longest cycle has length $p=10k+3$.

Set $b=5k-1$. On that longest cycle take values

$$
x_j=\frac{(1+jb)\bmod p}{b},\qquad 0\le j<p .
$$

Steps are $+1$ or $-(1+5/b)$. There are $b+5$ of the former and $b$ of the latter. No order-preserving integer labels can close around this cycle because $k(b+5)>(k+1)b$. At indices $0,m$ the values are $1/b,0$ since $mb=kp-1$. On each remaining path use $k$ up-steps and $k$ down-steps of length one, lengthening one down-step by $1/b$.

The graph has nine faces. Its plane dual is a nine-cycle with one parallel bundle per path. Direct all paths from the first endpoint to the second and all dual bundles cyclically. Then the signed differences are a dual flow since every path has the same total difference. An odd cut in the dual selects an even number of bundles with odd total size, hence at least one odd and one even length. The minimum is $4k+1$. The flow meets **the actual finite bound** used by [Lean][finite] at $t=(4k+1)/2+1/10$, as $2t/(t-1)=2+5/b$. This verifies feasibility at the proof's parameter, without claiming the construction necessarily chooses this flow.

A different map works. Send the endpoints to adjacent cycle vertices. An odd path can follow the edge once and add backtracks. An even path can go the other way around $C_m$ in $2k$ steps and add backtracks.

## Does the obstruction persist after reducing to a regular dual?

Yes. The [earlier test](../../../proof-scope/Odd215.md) on a dual with $h=2m+8$ odd vertices left open whether the problematic cut could occur on a real witness at the stronger finite bound. Put

$$
d=m+4,\quad h=2d,\quad b=kd-1,\quad c=md-2,\quad \lambda=2m-1.
$$

Start with a rim on $d$ vertices $v_i$ in cyclic order and two poles, one inside and one outside. Replace the rim edge from $v_i$ to $v_{i+1}$ by a path of length $s_i=m-\mathbf1_{i\in\{0,1\}}$. Join both poles to $v_i$ by separate paths of length $r_i=k+\mathbf1_{i=1}$. Use distinct internal vertices for all paths.

The dual is a prism with two rows. Each row has $r_i$ parallel edges between positions $i-1$ and $i$. The two positions at index $i$ are joined by $s_i$ edges. All $h$ vertices have degree $r_i+s_i+r_{i+1}=\lambda$. A cut nonconstant on one row crosses at least $2k$ edges there. If the other row is constant it also crosses at least $2k$ edges between the rows. If both rows are nonconstant their combined contribution is already at least $4k$. Separating the two whole rows costs $c$. Hence the minimum odd cut is $\lambda$, attained at a singleton. The primal has odd girth $\lambda$ as well. A cycle through one pole uses two radial paths and a nonempty rim interval, so has length at least $4k$. A cycle through both uses four radial paths. The faces have length $\lambda$.

Set both poles to zero. In units of $1/b$ set

$$
T_i=b r_i+((i-2)\bmod d)
$$

at $v_i$. On each radial path start with steps $b$ and add its residue to one step. On rim path $i$ take $k-\mathbf1_{i=1}$ up-steps of $b+d$ and fill its remaining length by down-steps of $b$. Their sum is $T_{i+1}-T_i$ at every position, including the wrap. The differences around each face telescope, yielding a dual flow after orienting dual edges consistently across primal edges. It meets the stronger bound, since

$$
4(h-1)b-d((\lambda-2)h+2)=4,
\qquad
2+d/b<\frac{2\lambda h}{(\lambda-2)h+2}.
$$

The row cut corresponds to the whole rim. It has $b$ up-steps and $b+d$ down-steps, so its size is $c=md-2$ with imbalance $d=m+4$. An order-preserving correction fails by exactly one unit, $k(b+d)-(k+1)b=1$. At this stronger bound the first possible negative cycle from the general calculation has length $c$ itself.

Nevertheless the graph maps to $C_m$. Send both poles to zero and follow positive steps along each radial path to label $r_i$. Each ordinary rim path can run once around the cycle. The two shorter ones have endpoints differing by one and can use the other $m-1$ edges. This realizes a failure for the given flow directions only.

Run `python3 -I -B rounding.py` and compare [rounding.log](rounding.log). The [checks](rounding.py) verify both families through $k=64$, compute the minimum odd cut of each weighted prism by a two-vertex dynamic program and check 216 finite threshold cases. The general arguments are written proofs.

[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/intro.tex#L84-L91
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/odd.tex#L41-L45
[floor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L35-L57
[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Planar.lean#L59-L78
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L90-L93
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/OddCuts.lean#L38-L46
