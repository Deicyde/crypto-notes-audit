# Note 219 · Can the outside labels be ignored?

**Deleting the outside labels can give a smaller mean, even for a container in the first round at the paper's chosen parameters.** The [paper conditions on their values][step] and [Lean averages over the corresponding links][mean]. Both arguments work. The direction that fails is unnecessary.

We replaced both the random-face estimate and the correlation inequality in Lean. With those two source modules omitted, the [original downstream proofs][main] still establish short paths, the finite diameter bound and its uniform asymptotic version with leading constant $10\sqrt6$. The replacements give two quantitative checks on the proof. They share the rest of its argument.

## A sharp bound on the part of a random face that matters

For a downward-closed family $K$ containing the empty set, let $Z_K(w)$ be the sum of the products of nonnegative weights over its faces and $\Phi_K=\ln Z_K$. Write $K_x$ for the link of $x$, obtained by removing $x$ from all faces containing it. Give a face weight $\prod_{x\in U}(\sigma_x+\mu_x)$. In the expansion, mark each element coming from $\mu$. The chance of a mark at $x$ is $\mu_x Z_{K_x}(\sigma+\mu)/Z_K(\sigma+\mu)$. The two weights may overlap.

[Weighted.lean](Weighted.lean) proves the stronger estimate

$$
\sum_x (1+\mu_x)\ln(1+\mu_x)\, Z_{K_x}(\sigma+\mu)
\ \le\ Z_K(\sigma+\mu)\,\Phi_K(\mu).
$$

The [upstream inequality][mean] follows because $(1+y)\ln(1+y)\ge y$. The coefficient is best possible at each $y$, already on one label with no background weight. In [Step 1 of the container proof][full], where the marks are precisely the labels of $\Gamma$, this gives $\Phi_K(b;\Gamma)\ge(1-\delta)(1+b)\ln(1+b)|\Gamma|$. The proof needs only $(1-\delta)b|\Gamma|$.

**Proof.** First take $\sigma=0$. Delete a coordinate of weight $y$, writing $A$ for the remaining partition sum and $B$ for the link sum. Downward closure gives $A\ge B\ge0$. Write $g(t)=t\ln t$ with $g(0)=0$. The intervals from $B$ to $(1+y)B$ and from $A$ to $A+yB$ have the same length. Convexity gives

$$
g(A+yB)-g(A)\ge g((1+y)B)-g(B)
=y g(B)+(1+y)\ln(1+y) B .
$$

Induct on the coordinates in the sum. The other coordinates' contributions split between the deletion and the link with multipliers $1,y$. The last term pays exactly for the new coordinate. For background weights, group the expansion by the set $T$ of unmarked elements. Apply the result in the link of $T$ and bound its log partition sum by $\Phi_K(\mu)$. The Lean proof includes zero weights and empty links.

**When is this exact?** Let $D$ consist of labels of positive $\mu$ whose singletons belong to $K$. Equality holds precisely when every face $T$ of positive background weight is disjoint from $D$ and $T\cup D$ is a face. To see necessity, first use the $T=\varnothing$ term. If a subset of $D$ were a minimal nonface, split first on one of its elements. The other elements witness $0<B<A$, giving strict convexity. Thus $D$ is a face. For each other contributing $T$, equality of link and original partition sums requires the link to contain $D$. Conversely this condition makes the marked part a free product over $D$. This characterization is a written argument.

## A first window where deletion gives the wrong comparison

Use the [prescribed scales][scales] and [choice of levels][choice]. Put $r=8$, $d=2^{383}$, $t=M(r,d)$, $n=2t+2$, $a=1/\rho=2^{25}$ and $\delta=\rho/8$. Then $\ell=\ln(4a)$, $q^8=2da\ell$, $h=q^7/n$ and $b=d/(16anq)$. Write $w=\lfloor t/(2P+2)\rfloor$ for the [window width][window].

Split $t$ data labels into $m=d/2$ groups of $u=t/m$ each. Add two special labels and one private label per layer. In layer $i$, allow at most one data label per group, at most one special label and optionally the private label $i$. In the last layer only, also allow the bare pair of special labels. This is a [layer system][layers]. Every maximal face contains its own private label except for the pair, which occurs just once. Every other face occurs on an interval. Rank is at most $m+2\le d$.

[Exact rational bounds](marked.py) give $2^{51}<q<2^{52}$, $2^{302}<bn<2^{303}$, $wb>2^{148}$, $uh<1$ and $\max(ub,2b)+b^2<\delta$. The rank cap gives the required [starting smallness][start]. The first and last windows cannot split even allowing $4\rho n$ exceptions. One side would get more than $n/8$ data labels. If $x_i$ of them lie in group $i$, their log partition sum alone is $\sum_i\ln(1+h x_i)\ge h\sum_i x_i/2>\rho hn$.

Use the last window's union and the empty fingerprint at the [first test][test]. The partition sum at weight $b$ is

$$
Z=(1+ub)^m(1+2b)(1+wb)+b^2.
$$

The ordinary product term has link-to-total ratios $1/(1+ub)$ for data, $1/(1+2b)$ for special labels and $1/(1+wb)$ for tags in the window. Adding the pair reduces the first two ratios by at most $b^2$ and cannot increase the tag ratios. Other tags have zero link. Hence the actual [strict container test][rule] selects exactly the data and special labels. It clears the size threshold.

In the product term alone, the mean count inside this container is

$$
E=\frac{mub}{1+ub}+\frac{2b}{1+2b}>2 .
$$

The extra pair contributes exactly two. Deleting the outside weights divides the product mass by $1+wb$ and leaves the pair's mass unchanged. Its relative weight increases, so the mean **strictly decreases**. Conditioning instead on an occupied tag leaves mean $E$. This is why conditioning and simply deleting the exterior cannot be interchanged. The difference may be tiny. The example demonstrates the direction only.

## An independent check of the overlap inequality

The [other branch of the proof][share] uses [positive correlation][paper] for two complexes $L,R$. The [original code][corr] uses the four functions theorem. [Overlap.lean](Overlap.lean) proves directly, for every chosen coordinate $x$,

$$
Z_{L\cap R}(w)\prod_y(1+w_y)-Z_L(w)Z_R(w)
\ \ge\ w_x (A_L-B_L)(A_R-B_R),
$$

where $A,B$ again denote deletion and link sums at $x$. Indeed the left side equals the displayed correction **plus** $(1+w_x)$ times the two smaller excesses added with weights $1,w_x$. Induction gives nonnegativity. This also characterizes equality in the product inequality. On positive-weight coordinates the two membership tests must depend on disjoint sets of coordinates. A positive difference $A-B$ is exactly a positive-weight witness that toggling that coordinate can change membership. Disjoint dependence gives independence under the product law. This characterization concerns the product bound before replacing $\prod(1+w_y)$ by $\exp(\sum w_y)$.

## Impact and reproduction

The two routes meet at [the dichotomy][share], then [the step][advance], [long minor][minor], [recursion][rec] and [Theorem 1.1][main]. Three further checks test the size of the [fingerprint budget](Fingerprints.md), the [largest possible shared set](Shared.md) and [what pays for each step](Charges.md). The examples concern admissible layer systems. No claim about their realization as polyhedra is needed.

Run `sh replay.sh /path/to/crypto-notes` with Lean 4.34.1 and an absolute `LEAN_PATH` for the pinned project's Mathlib build. [The script](replay.sh) uses [33 pinned source bodies](diameter.py) in dependency order, grouped into a support module and a downstream module. It checks the original and replacement versions separately. This scoped replay omits the examples and the rest of the repository.

[The trace](Trace.lean) follows declaration values in the two modules and records direct references to the external four functions theorem. [Original](Original.log) and [revised](Revised.log) logs show its removal on all three paths. The trace does not explore arbitrary Mathlib dependencies. All 53 original and 57 revised axiom reports use only propositional extensionality, classical choice and quotient soundness. [Integer checks](marked.log) cover 54,108 marked inequalities and 111,556 intersection inequalities, including the equality conditions, on all 167 complexes on four labels with the indicated weight choices. A separate 1,153-face model exhibits the decrease directly. Only the two strengthened inequalities and downstream implications were checked in Lean.

[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/dichotomy.tex#L25-L36
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Containers.lean#L45-L53
[mean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/PartitionFunction/MeanSize.lean#L65-L84
[full]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Containers.lean#L50-L68
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/partition.tex#L31-L59
[corr]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/PartitionFunction/Correlation.lean#L15-L32
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L5-L13
[scales]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L3-L14
[window]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L141-L154
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/layers.tex#L9-L17
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L114-L121
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L55-L68
[share]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Dichotomy.lean#L67-L92
[advance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Steps.lean#L77-L102
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/LongMinor.lean#L103-L136
[rec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Recursion.lean#L15-L47
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Main.lean#L14-L50
