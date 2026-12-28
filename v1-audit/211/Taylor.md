# Note 211 · Can a sampled zero make halving impossible?

**Yes, even if we optimize the split at that zero subject to its Taylor rank bound.** At order four over the field of size $2^{32}$, the paper’s procedure can select a point where every Taylor expansion, followed by the specified restriction, leaves **23/24 of the original analytic rank**. This fraction can approach one. Even a different split meeting the local rank budget must leave more than half in this example.

[Theorem 1.1][main] survives. The [halving claim][half] concerns an average. The [Lean proof][leanhalf] also averages before using the factor of two. We checked two possible sources of a mismatch with the [paper’s Taylor argument][prop]. The formal conditions recover its exact change of coordinates, and the mixed derivative works in characteristic two.

## A positive-probability history

Take $d\ge3$, $k=d+1$, $Q=4^{k^2}$ and $B\ge 3\cdot2^d$. Over $K=\mathbb F_Q$, use $d$ inputs in $K^B$ and the coordinate products

$$
F_j(x)=\prod_{i=1}^d x_{ij},\qquad 0\le j<B.
$$

This gives a $k$-linear form by pairing $F$ with the last input. By [the rank definition][rank] and independence across coordinates, its analytic rank is $r=B a$ where $a=-\log_Q(1-(1-1/Q)^d)$. We have $a>2/3$ since the probability in the logarithm is at most $d/Q$ and $d^3<Q$.

In the [paper’s sample][sample] start at $u=0$. Choose constant polynomials with values $p$ as follows, writing each coordinate down the $d$ inputs.

* For $j=0$ use $(0,1,\ldots,1)$.
* For each $j>0$ use $(0,0,1,\ldots,1)$.

At every index $i>1$, the equation has a fixed zero first argument. At index one the chosen first argument is zero. Constants meet all degree bounds and each allowed choice has positive probability under [uniform sampling][sweep]. Every evaluation point gives this $p$. This example therefore avoids the [possible failure to realize an abstract record](Lifts.md).

The [enlarged system][system] is $G=(F,0,\ldots,0)$. Its only nonzero Jacobian row picks out $x_{10}$, so $s=1$. The [pointwise partition rank budget][local] is $2^d-1$. For **any** split $F=M+L$ within that budget,

$$
\operatorname{arank} L\ge r-\operatorname{prank} M\ge r-(2^d-1)>r/2.
$$

Indeed, analytic rank is subadditive. Evaluate two maps on disjoint inputs, so the probability of simultaneous zero factors. Identify corresponding inputs and add the outputs, a [restriction][rank] which cannot increase analytic rank. A single product has analytic rank at most one because its scalar factor vanishes with probability at least $1/Q$ by conditioning on all but one of its arguments. This proves the displayed estimate. The restriction on $M$ here is the cost attached to this particular zero. The main-part allowance in the averaged proposition is different.

## Does the weaker formal interface lose any zeros?

[Lean’s expansion][expansion] asks for an identity and injectivity on deformations. [Step 3 in Lean][count] proves a count inequality. The [paper][bijection] has an exact bijection. In fact the formal interface implies that bijection for **every** expansion with the prescribed dimensions.

Use the [jet ring][ring] $R=K[e_1,\ldots,e_d]/(e_1^2,\ldots,e_d^2)$ and let $\mathfrak m$ be its elements of constant term zero. Write $g$ for the $s$ selected components and $W$ for the $n-s$ linear rows. At a zero $p$, the identity is

$$
G(p+z)=\sum_i g_i(p+z)M_i(p+z)+\kappa(Wz),\qquad z\in\mathfrak m^n.
$$

First $\kappa(0)=0$. Suppose $g'(p)v=Wv=0$. Set $z=e_{[d]}v$, where $e_{[d]}=e_1\cdots e_d$. Then $g(p+z)=0$ because all terms of order two and higher vanish. The identity forces $G(p+z)=0$. Both $p+z$ and $p$ are deformations with the same $W$ value. Injectivity gives $z=0$, hence $v=0$. The square matrix with rows $g'(p)$ and $W$ is invertible.

To solve for $z$ from $(g(p+z),Wz)$, take coefficients of $e_S$ in order of increasing nonempty subset size. The unknown coefficient $z_S$ has this same invertible matrix at each step. Every nonlinear term uses only smaller subsets. This gives existence and uniqueness. Set the first target to zero. Each zero of $\kappa$ now gives exactly one deformation of $p$, and conversely. This proof requires no assumption that the record came from the specific [inverse construction][inverse].

## Exactly how much rank remains

In our example the invertibility just proved forces $g=F_0$. On the jets above $p$, $g=0$ says exactly $z_{10}=0$ because the other factors are units. Write $H=\{v:v_{10}=0\}$. The restriction $W|_H$ is invertible, so $P=(W|_H)^{-1}W$ projects onto $H$ and has the form $Pv=v+v_{10}\delta$ with $\delta_{10}=1$ in characteristic two. Taking $Pz$ in the expansion shows that $\kappa(Wz)=G(p+Pz)$ on all jets.

The [Taylor remainder][split] therefore takes the $d$-th mixed derivative of $G$ after applying $P$ to the directions. For each $j>0$ that derivative is the permanent of the matrix of the $d$ projected directions in block $j$. It equals the determinant in characteristic two. No division by $d!$ occurs. Under the [paper’s restriction][restriction] each direction $i$ is supported on input $i$. Only the first direction can change under $P$. The other $d-1$ columns force their corresponding rows in the determinant, so the remainder becomes

$$
L_0=0,\qquad L_j=(x_{1j}+\delta_{1j}x_{10})\prod_{i=2}^d x_{ij}\quad(j>0).
$$

Condition on $x_{10}$. The shifted entries are still independent and uniform, giving $\operatorname{arank} L=(B-1)a$ for every choice of coordinates. Every component of $F-L$ shares the scalar factor $x_{10}$, and component zero is nonzero, so the main part has partition rank exactly one. The 23/24 case takes $d=3$ and $B=24$.

## Why the defect can be much larger

Before the restriction, the projected directions are independent and uniform in $H$. The $B-1$ surviving determinants use independent uniform matrices. The analytic rank of this remainder is

$$
(B-1)\left[-\log_Q\left(1-\prod_{i=1}^d(1-Q^{-i})\right)\right]<B-1
$$

by counting independent columns. In contrast, its [defect bound][defect] is $t=-(B-1)\log_Q\Pr[XY=0]$ for independent uniform $X,Y\in\mathfrak m$. The first block simply sets one jet to zero, already charged by $s=1$. In every other block the last $d-2$ factors are units.

Let $A$ contain $\lfloor d/2\rfloor$ directions. The chance all nonconstant coefficients of $X$ indexed inside $A$ vanish is $Q^{-(2^{|A|}-1)}$. Otherwise pick a nonempty $T\subseteq A$ with $X_T\ne0$. In the product $XY$, inspect coefficients indexed by $T\cup J$ for nonempty $J\subseteq A^c$. Freeze all coefficients of $Y$ other than those indexed by such $J$. The equations for the rest are triangular in increasing size of $J$, with diagonal $X_T$. Thus the probability of a zero product is at most $2Q^{-(2^{\lfloor d/2\rfloor}-1)}$, and

$$
t\ge(B-1)(2^{\lfloor d/2\rfloor}-1-\log_Q 2).
$$

This exponential loss occurs in bounding the remainder by the defect, even with the exact count in Step 3. The [entropy argument][entropy] bounds the **mean** defect. It need not bound each value. The [last step][finish] uses the mean costs of both parts, so this history gives no contradiction to the claimed constant or the main theorem.

We can also characterize equality in the [analytic rank estimate][last]. It holds exactly when every mixed derivative of $\kappa$ of orders $1$ through $d-1$ vanishes at zero. If one is nonzero, a jet supported on just those singleton directions has nonzero value but zero top coefficient. This makes the first probability inequality strict. Conversely, for any jet input, the coefficient indexed by a nonempty set $S$ is a sum over partitions of $S$. Each partition contributes the mixed derivative of order its number of blocks, applied to the input vectors indexed by those blocks. This follows by grouping terms in the monomial expansion according to which disjoint sets they use. If all lower derivatives vanish, only the full set split into singletons can contribute. The top coefficient is then the derivative itself, evaluated on independent uniform vectors. Applying $W$ to uniform directions preserves uniformity since $W$ is onto.

## Reproduction and limits

Run `python3 -I -B taylor.py` for the [exact checks](taylor.py) and compare [the output](taylor.log). The script checks all 128 zero-constant squarefree polynomials in three variables on all $2^{21}$ triples of binary jets with three directions. It also counts multiplication ranks in two through four directions and tests all 256 tangent projections on a three-block binary example. The binary experiments test the algebra. The rank inequalities use the actual field sizes for $3\le d\le12$. The general proof above is by hand. It gives no estimate that the displayed history is typical and uses no claim about which witnesses an existential proof must select beyond the stated Taylor conditions.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/intro.tex#L20-L27
[half]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L5-L10
[leanhalf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L29-L65
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L34-L39
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/prelim.tex#L3-L19
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L14-L38
[sweep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L45
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/EnlargedSystem.lean#L41-L47
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L19-L27
[expansion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/InverseFunction.lean#L112-L126
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/Decomposition.lean#L40-L49
[bijection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L58-L63
[ring]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L7-L21
[inverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/InverseFunction.lean#L52-L81
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/Decomposition.lean#L21-L36
[restriction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/EnlargedSystem.lean#L49-L58
[defect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/Derivatives.lean#L32-L41
[entropy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L88-L113
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L5-L15
[last]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L65-L70
