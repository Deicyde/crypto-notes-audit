# Finding 57 · How large can the discrepancy be?

In the [original standard game](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L136-L153), a generated binary wire can make the paper and Lean disagree on **$(1-o(1))\,2^{-w}/8$ of the entire row space** at that step. The denominator is all rows, including those removed earlier. This is within a factor four asymptotically of a universal upper bound on rows newly discarded by a binary wire.

There is an important qualification. At this largest scale, the opposing columns have already been deleted. A second choice below keeps opposing columns alive through the wire, with disagreement within a polynomial factor of the universal bound. Both examples occur on essential wires in complete circuits. Neither violates the lower bound.

## Scale and upper bound

Use the notation $2r=LM$ and the [two pruning rules](Generated.md). Take any integer $1\le t\le L/2$ and let $B$ be the OR of bit $k$ of the first $t$ start words. On rows this means a root copy among those $t$ with positive potential. On columns $B=0$ occurs independently at each of the $t$ copies when its potential is zero or exceeds $M$, giving probability $2^{-t}$ for the conjunction.

We construct a wire $g$ with triangle $T\times\{B=0\}$ and $g\le B$. All of $T$ reaches this step under both rules. The paper discards every row of $T$, while Lean retains a fraction $1-o(1)$. The resulting disagreement on these rows, as a fraction of all rows, is
$$
(1-o(1))\frac{t}{4L}\,2^{-w}.
$$

| Choice | Fraction of all rows witnessing disagreement | Fraction of all columns surviving opposite them |
|---|---:|---:|
| $t=1$ | $\sim 2^{-w}/(4L)$ | $\sim1/2$ |
| $t=\lfloor\log_2(1/\theta)\rfloor-1$ | $\Theta(2^{-w}/(w^2\log w))$ | $\sim2^{-t}=\Theta(\theta)$ |
| $t=L/2$ | $\sim2^{-w}/8$ | zero |

Here $\theta=(4NL+4)^{-w}$ is the [actual threshold](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L132-L135). The middle choice is within one copy of the largest possible $t$ in this OR construction for a surviving opposite column. Even with all columns available, [DenseBelow](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/DenseColumns.lean#L40-L43) on the empty domain requires $2^{-t}>\theta$.

For any incoming set of rows, [the paper's attainment count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L11-L17) improves to $2^{-(w+1)}$ by maximizing the same penalized density whenever the exceptions exceed that amount. The maximizing domain then has size **at most** $w$, which suffices. The [additional shifting loss](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L20-L29) for two scores is at most $2w(2N+1)^w/M=o(2^{-w})$. Thus at most $(1/2+o(1))2^{-w}$ of all rows can be newly lost at a binary wire under the paper's rule. This comparison concerns a single step, not accumulated differences between histories.

## Construction

Use the [protected prefix](Protection.md), with the above $B$ in place of the single start bit. Form it just after the inputs and constants, before the masked wires. The extra ORs depend on the root alone and use only high bits. They still fit the stated bound $P=4m+N+e+32$, since there are at most $L$ extra gates. Use the same $A$ and protected set $E=E_P$.

The controls are the root and $w-1$ vertices of layer two. Independently allow any of the first $t$ copies at the root and any of the first $L/2$ copies at each other control. Allow potentials $p$ with
$$
\lfloor p/A\rfloor\ge\sqrt M,\qquad P<p\bmod A<A-P .
$$
Here $k$ is even. The discarded potential fraction is $o(1/w)$ since $A$ is polynomial, $A\ge128P^2$ and $P\ge m\ge w^{10}$. No control has $r$ available labels. All must be pinned at a score-one test.

Take three other vertices in layer two as active positions. The remaining $D=N-w-3$ positions are called the suffix. For a free position, allow potentials at least $(P+1)A$ and residues at cyclic distance greater than $P$ from zero and from every already chosen neighbor's residue. This leaves at least
$$
R=\left\lfloor LM\left(1-\frac{(P+1)A}{M}-\frac{(N+1)(2P+1)}{A}\right)\right\rfloor
$$
labels, with $(R/(LM))^D=1-o(1)$ since $N^2/P=o(1)$. Lists below always take the indicated number of first legal choices in fixed order. At each active position reserve two labels as markers 0 and 1 with the same legal potential and different copies. The three active positions have no edges between them or to controls.

Put $s=5r/4$ and $H=r^3-6r^2+4$. For **each** control tuple admit these rows.

1. **No marker.** Take $s$ distinct legal nonmarker labels at each active position. Number them $1,\ldots,s$ and keep the first $H$ triples by sum modulo $s$, then lexicographic order. For each triple fill the suffix sequentially with $R$ choices per position.
2. **With markers.** First fill the suffix with $r$ choices per position, avoiding also the reserved marker residue at any adjacent active position. This just includes those neighbors in the count for $R$. For each of these $r^D$ suffixes take $r$ legal nonmarker labels at each active position, numbered $1,\ldots,r$. The lists can depend on that suffix. Admit all triples with exactly one marker except when both other indices are 1. This gives $6(r^2-1)$ choices. Also admit the four all-marker triples of even binary parity.

There are enough choices even after excluding the two markers since $R/(LM)\to1$. The disjoint branches are recognized by checking for a reserved marker. Lists, ranks and memberships are computable as in [the prefix construction](Protection.md), with no enumeration of exponentially many labels. All resulting rows lie in $E$.

### Weighted feasibility and uniform impossibility

Give each unmarked triple total weight one split equally over its $R^D$ suffixes. Give each one-marker row weight $r^{-D}$ and each all-marker row weight $r^{-D}/2$. The total is $r^3$.

For any $l$ prescribed suffix labels, each unmarked triple contributes at most $R^{-l}\le r^{-l}$, and at most $r^{D-l}$ of the marked suffixes are possible. For $j$ prescribed active labels we must therefore verify the following counts against $r^{3-j}$.

* A fixed marker leaves weight $r^2-1+1=r^2$ per marked suffix before the factor $r^{-D}$. A further nonmarker leaves at most $r$ choices, a second marker leaves at most one special, and full triples have weight at most one.
* For $j=1,2$ prescribed nonmarkers put $d=3-j$. The marked triples per suffix and the unmarked triples in total contribute at most
$$
2d r^{d-1}+\lceil H/s^2\rceil s^{d-1}
\le 2d r^{d-1}+(4/5)^j r^d+s^{d-1}\le r^d
$$
for $r\ge64$. Full nonmarker triples contribute at most one. For $j=0$ use the total weight.

After normalization this proves all joint caps. To rule out a uniform subset, consider any feasible law, scaling its mass by $r^3$. The unmarked class has mass at most $H$ by the active-triple caps. The one-marker class has mass at most $6(r^2-1)$ by the **full-row** caps. Let the two deficits from these upper bounds be $a,b\ge0$. The all-marker mass must be $2+a+b$. Summing the six one-marker **label** caps, each $r^2$, gives
$$
6(r^2-1)-b+3(2+a+b)\le6r^2.
$$
Thus $a=b=0$. Every one-marker row must occur at its full cap $r^{-D}$ in scaled units. A uniform subset would give every selected row this mass. For each marked suffix and each marker label, the joint cap leaves just one slot after the $r^2-1$ required one-marker rows. Any two distinct even-parity triples share a marker. At most one can therefore be selected per suffix, giving scaled mass at most one where two are required. This contradiction allows the active lists in the marked branch to depend on the suffix.

### Full history and size

During the two guarded copies of the predicate circuit, the [root-only witness](Protection.md) works at any of the first $t$ root copies. After $j$ copy wires it preserves all rows of $E$ there with $\lfloor p/A\rfloor\ge P+1+j$, using $p$ and $p-A$ at the preceding step. Since the prefix has polynomial length, this retains every target row. At $g$ the uniform test fails even with unchanged pins. In the weighted test, any subset can shift by $A$ if every control has $\lfloor p/A\rfloor>\sqrt M$. This fraction tends to one by a union bound. The fraction of all rows in $T$ is the control fraction times
$$
\frac{H R^D+(6r^2-2)r^D}{(LM)^{D+3}}\sim\frac18 .
$$
The control fraction is $(1-o(1))(t/L)2^{1-w}$, giving the claimed scale.

For completeness use $h$ from [part 5 of the prefix proof](Protection.md), zero on $T$ and one on all other winners. In an optimal monotone Boolean circuit, or the short real circuit, feed $z\wedge(g\vee h)$ in place of each input $z$. Winners are unchanged and losers cannot become winners. OR into the output one extra term, $g$ AND all the one-bits of the input $x_0$ with zero start words, all move words $2M$ and all finish words $3M$. This term is sound since $g\le B$, so a start word of at least $M$, nonnegative decoded moves and a finish gain of at least $M$ guarantee a win. Setting $g=0$ loses every member of $T$, while setting $g=1$ wrongly accepts $x_0$. The extra cost is polynomial.

## Survival of the opposing columns

Set $\Delta=\lfloor M/P^3\rfloor$. After raw input wire $j$ all columns whose potentials lie in $[j\Delta,2M-j\Delta)$ survive. To prove this by induction, fix any at most $w$ entries from such a column. For a score of one the entire previous core qualifies. For score zero we need the raw bit to remain zero under a uniform completion. If both relevant entries are fixed the bit is already determined. Otherwise the following bounds apply.

* For a start, every bit below the top is zero for half the full range of free potentials. The top bit is zero except at potential zero. For a finish, use position zero for a lower bit, and position $k$ with potential below $M$ for the top bit.
* On a move a zero requires the intended successor, already correct if fixed and otherwise costing $1/n$. With one potential fixed, each bit below the top of $2M+q-q'$ is zero for half the full range of the other potential. For the top bit we need $q<q'$. The previous interval has at least $\Delta$ suitable choices since the fixed potential lies in the new interval. If neither entry is fixed, first choose one potential in the new interval, of probability at least $1/2$.

Discarding the endpoints outside the previous interval still leaves at least $\Delta$ choices for each half-range test. All other free potentials jointly meet the previous interval with probability at least $1-NLm\Delta/M>1/2$. These bounds give at least $\Delta/(8nM)>\theta$ eventually for every conditioning. This proves the induction. Constant wires leave the core intact.

Every later wire through $g$, including each partial OR, is at most $B$. Conditional on any at most $w$ entries of a core column with $B=0$, the fraction of completions in the final raw core with $B=0$ is at least
$$
2^{-t}(1-2NLm\Delta/M)=(1-o(1))2^{-t}.
$$
Indeed each unfixed trigger potential has probability $1/2$ of meeting its trigger restriction, and conditioning on it at most doubles the endpoint loss. This common set survives by induction whenever $2^{-t}\ge2\theta$. At $t=L/2$, the wire $B$ itself eliminates every opposing column since $2^{-t}<\theta$. The row discrepancy still occurs.

[Finite checks](mass.py) · [Exact output](mass.log). The general construction and survival estimates are written proofs.
