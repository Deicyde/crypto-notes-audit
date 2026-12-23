# Note 185 · The least number of auxiliary vertices

The [paper's parity gadget](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/gadget.tex#L19-L31) pays one auxiliary vertex per violating weight, including both endpoints when the right side is one. We can characterize the best possible vertex count and, **at that minimum count**, the lowest possible cost at zero. The argument allows arbitrary edges between auxiliary vertices. There is no symmetry assumption on those vertices.

Let the even arity be $n=2h\ge4$, the required parity $a\in\{0,1\}$ and the set of variables assigned one be $S$. Use the [anchored cut model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/NoIdealGadget.lean#L25-L45) with arbitrary nonnegative edge weights, two fixed opposite anchors, and free placement of auxiliary vertices. Combine parallel edges and count a crossing edge once. Require the [exact cost profile](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Gadget.lean#L54-L73), up to an additive constant. Writing $s=|S|$, this is

$$
F(S)=F(\varnothing)+\tfrac12\left(s(n-s)+((s+a)\bmod 2)-a\right).
$$

The sharp bounds are

$$
\#\text{auxiliaries}\ge h-a,\qquad
\text{at equality}\quad F(\varnothing)\ge\left\lfloor (h-a)^2/2\right\rfloor.
$$

Both are attained with integer weights. As a separate necessity, if the two positive coefficients of the pair term and violation term are allowed to differ, the pair coefficient must be at least the violation coefficient. This follows immediately by submodularity at an interior satisfying weight, where their contributions to the discrete concavity inequality have opposite signs and equal magnitude per unit coefficient.

## How to attain both bounds

Use one auxiliary for each **interior** violating weight $i$. Join it to each variable by an edge of weight one and to anchors zero and one with weights $(2i-n)_+$ and $(n-2i)_+$ respectively. Here $x_+=\max(x,0)$. Compared with the paper, this removes $\min(i,n-i)$ edges to each anchor. Whatever the auxiliary does, it saves exactly that much cost. The two endpoint terms, when present, sum to the constant $n$ after minimization, so omit both. Thus the profile is unchanged up to a constant. At zero the cost is $\sum_i(n-2i)_+$ over the remaining indices, the stated floor by summing every other integer. The original cost at zero is $h(h+a)$.

## The lower bound on vertices

Write $B(S)$ for the inclusion-smallest optimum set of auxiliaries on side one. It exists since intersecting two optima for the same terminals gives another optimum. The same holds for the greatest optimum by union. Both choices are monotone in $S$. Indeed for $S\subseteq T$ the intersection and union of optimal placements are optimal at $S,T$ by [cut submodularity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/NoIdealGadget.lean#L10-L24). This proves monotonicity by minimality or maximality.

Consider a square of assignments with base $U$ and two additional variables $x,y$. Its slack, the sum of the two middle costs minus the two extreme costs, is **zero** at satisfying middle weights and **two** at violating ones.

* At zero slack, take any optimal cuts for the middle assignments. Their own submodularity slack is twice the weight between their two set differences. This must vanish, since the intersection and union cannot beat their respective optima. In particular $x$ and $y$ cannot be joined. Every pair can be tested at an interior satisfying weight, so all direct variable-to-variable weights vanish.
* At slack two, $B(U)$ must differ from $B(U\cup\{x,y\})$. Otherwise use the common placement at both middle assignments. Its two middle costs sum to the two extreme costs, since there is no direct edge between $x,y$. This contradicts positive slack after minimization.

Along any maximal chain from zero to all ones, the length-two intervals centered at interior violating weights have disjoint steps. Each requires at least one new auxiliary. There are $h-a$ intervals. The same argument applies to greatest optima.

## Why the minimum count forces common thresholds

Suppose there are exactly $h-a$ auxiliaries. In every chain each of these intervals adds exactly one, with none added elsewhere. The first placement is empty and the last is full. At every satisfying weight $s$, both extremal optima therefore have size $(s-a)/2$ and must coincide. Write $B(S)$ for that unique placement.

Take satisfying weights $s-2,s$ in range. For a fixed $(s-2)$-set $U$, let $b_{xy}$ be the sole new auxiliary for $U\subset U\cup\{x,y\}$. **Both $x$ and $y$ are joined to $b_{xy}$ with weight at least one.** For the two middle assignments use the placement at $U$ for $U\cup\{x\}$ and the placement at the top for $U\cup\{y\}$. Their cut slack is twice the weight from $x$ to $b_{xy}$ since $x,y$ are nonadjacent. It must be at least the optimal slack two. Swap $x,y$ for the other bound.

Now suppose $b_{xy}\ne b_{xz}$. Apply zero slack to the two weight-$s$ assignments adding $x,y$ and $x,z$. There is no edge from $b_{xy}$ to $z$ or from $b_{xz}$ to $y$. Consequently $b_{yz}$ is a third distinct new auxiliary. By monotonicity all three would occur by the time $x,y,z$ were added. At most two can have been added at that point, by the chain count. This contradiction proves that all pairs outside this $U$ give the same new auxiliary. If there are only two outside variables the conclusion holds directly.

Any two adjacent $s$-sets differing by one swap contain a common $(s-2)$-set. By the preceding argument they have the same placement. Any two $s$-sets are linked by swaps. The first satisfying level already has the empty placement. Thus each interval has one common new auxiliary independent of the chain, and the edge bound above applies to **every** variable by choosing it in the added pair.

## The bound at zero

Choose $s=h$ if this satisfies the equation and $s=h-1$ otherwise. There are $k=(s-a)/2$ auxiliaries on side one. The variable-to-auxiliary edges alone cost at least

$$
s(h-a-k)+(n-s)k.
$$

Subtracting the required profile increment $(s(n-s)-a)/2$ gives $\lfloor(h-a)^2/2\rfloor$. If the offset also attains equality, every variable-to-auxiliary weight is exactly one. Every variable-to-anchor weight and the anchor-to-anchor weight vanish. Indeed the central inequality must be tight for every assignment at this weight, and each variable can occur on either side. This does not constrain all weights between auxiliaries on the same side. There is no claim that the same offset is minimal with extra auxiliaries.

The general proof above is written. [The arithmetic test](constants.py) checks the profiles and central lower bound at all weights for even arities 4 through 80 and the three arities used in the source. [The results](constants.log) include the largest arity, 5,610. With right side one the count drops from 2,806 to 2,804 and the cost at zero from 7,870,830 to 3,931,208. [The separate reduction](Tests.md) uses the cheaper construction.
