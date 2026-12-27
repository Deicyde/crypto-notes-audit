# Note 211 · Can a saved family come from polynomials?

**Every single record can be impossible.** For every allowed field size at order three, in dimension 196, there is a distribution meeting all the Lean conditions on a family for which **no outcome** comes from polynomial solutions, of any degree. A second family passes exactly the same entropy tests with exactly the same values, and every one of its records has a polynomial realization. Even imposing the true sampler’s distribution on each argument separately allows the probability of an impossible record to approach one as dimension grows.

The record keeps slopes but discards squares of changes in a single direction. Two quantities can both start at zero and both rise with slope one. Their product then starts with a nonzero square term. The saved data declare that product zero, even though no choice of higher terms can make it identically zero. We embed this calculation in a family that also meets the statistical requirements.

This sharpens [finding 61](../../statement-comparisons/Conditioning.md). Earlier examples compared [conditional entropies](../../tensor-rank/Sharp.md). Here the obstruction is an equation that disappears when the polynomial is truncated. **Theorem 1.1 survives.** Lean proves that a real sample gives a family. It never needs the converse.

## The two requirements

Take $d=2$, $k=3$, a field $K$ of size $Q\ge4^9$ and the [specified parameters][degrees] $\eta=1/32$, $B_1=1024$, $B_2=2$. Use a bilinear map $F:K^n\times K^n\to K^n$. Pairing its output with the third input gives a trilinear form. The [record][data] keeps a starting zero $u=(u_1,u_2)$ and two vectors $X,Y$ over the [ring][jet]

$$
R=K[e,h]/(e^2,h^2).
$$

Write $x,y$ for their constant terms. One scalar jet in this ring stores four coefficients. The [family conditions][family] specialize as follows, numbering arguments from one as in the paper.

* Start with the entropy of the uniform law on the zeros of $F$. We use that law itself. Require $F(u_1,u_2)=F(u_1,Y)=F(X,Y)=0$ on the support.
* At step 2, condition on $u$. At step 1, condition on $(u,Y)$. Both the point entropy and one quarter of the jet entropy must be at least $n-(1+\eta)\rho_i$, in base $Q$. The expected ranks are those of $F(u_1,\cdot)$ at step 2 and $F(\cdot,y)$ at step 1.

The [paper][sweep] and the [formal sweep][construction] start with actual polynomials in two variables. A *lift* of a record means that at some common point $\alpha$, the substitution $\alpha+(e,h)$ produces its two jets, and the two polynomial equations $F(u_1,f_2)=F(f_1,f_2)=0$ hold identically. For impossibility we even waive the degree bounds. For existence we respect them. Realizability of each record by itself says nothing about the probabilities in the sweep.

## A block with no lift

On three coordinates take $F_0(v,w)=(v\cdot w,0,0)$. Conditional on each starting zero, put $w=u_1$. Choose two vectors $b_0,b_1$ perpendicular to $w$ and two vectors $a_0,a_1$ with

$$
a_i\cdot b_j\ne0\quad\Longleftrightarrow\quad i=j.
$$

For instance, after permuting coordinates let $w=(r,s,t)$ with $r\ne0$. Use $b_0=(-s,r,0)$, $b_1=(-t,0,r)$ and the last two coordinate vectors for $a_0,a_1$. For $w=0$ take the same pair of distinct coordinate vectors on both sides.

Draw a fair bit $j$. Set $X=e a_j$. In the first law take $Y=e b_j$, in the second $Y=e b_{1-j}$. Both laws pass the equations over $R$ because $w\cdot b_i=0$ and $e^2=0$.

Restrict any proposed lift to the line $\alpha+(T,0)$. The first three coordinates of both polynomials have constant term zero. Their linear coefficients are the chosen $a,b$. Thus the coefficient of $T^2$ in their dot product is **exactly** $a\cdot b$, independently of every unrecorded coefficient. It is nonzero for the first law. In the second law take $f_1=(\tau_1-\alpha_1)a$ and $f_2=(\tau_1-\alpha_1)b$. These work at every chosen center.

The laws agree on $(u,x,y,X)$ and on $(u,x,y,Y)$ separately. They also agree on all four tested entropies. The two points are zero, $Y$ has one fair bit given $u$, and $X$ is determined given $(u,Y)$ in either law. In particular the first-step rank and both first-step entropies are zero. This block alone would fail the entropy test.

## Paying the exact entropy cost

Append 193 independent scalar outputs $F_j(v,w)=v_jw_j$, using the actual sweep in each. Take independent starting zeros in all blocks. This makes the full start uniform, and ranks and conditional entropies add. For a scalar start let

$$
a=\Pr(u_1=0)=\frac{Q}{2Q-1},\qquad r=1-a.
$$

If $u_1=0$ then $Y$ is uniform on $R$, otherwise it is zero. If $Y=0$ then $X$ is uniform on $R$, otherwise it is zero. Indeed the degree bound two makes evaluation to the second jet a bijection in the centered squarefree basis. A nonzero polynomial forces its partner to vanish, and the unrestricted first polynomial maps onto the jets. This description is independent of the chosen center, so a shared random center introduces no dependence across blocks.

Both expected scalar ranks equal $r$. At step 1 the point $y$ is nonzero with probability $a(1-1/Q)=r$, and at step 2 the first starting value is nonzero with probability $r$. In each step the point entropy and the normalized jet entropy agree. They are $a$ at step 2 and $b=1-a+a/Q^4$ at step 1. Subtracting the required $1-33r/32$ gives surpluses

$$
s_2=r/32,\qquad
s_1=r/32-\frac{1-Q^{-3}}{2Q-1}>\frac{Q-33}{32(2Q-1)}.
$$

For $Q>6273$, $193s_2>193s_1>3$. This covers even a loss of three at either step in the first block. With 192 of these scalar blocks $192s_1<3$, so the first test would still fail. This is minimal for this particular construction.

The two distributions now satisfy every family condition. One is at total variation distance **one** from every distribution supported on polynomial solutions. The other has lifts at every point. They give identical data for the point-based splitting and the same numbers in the entropy inequalities.

## What if each argument has the true law?

For $m$ scalar outputs alone, impose the genuine joint distribution of $(u,x,y,X)$ and also that of $(u,x,y,Y)$, keeping the full vectors in each projection. Among families meeting both requirements the **exact largest probability** of no lift is

$$
1-(1-\nu)^m,\qquad
\nu=\frac{Q}{2Q-1}\frac{Q^3-1}{Q^8}.
$$

**Upper bound.** In any coordinate with $X=0$ or $Y=0$, take the zero polynomial on that side and the centered squarefree representative on the other. The stage equation ensures compatibility with $u_1$. If both are nonzero, the polynomial product cannot vanish. When both are nonzero the jet product can vanish only if the first jet has zero constant term, since any nonzero constant term makes it a unit. Also $u_1=0$. The fixed $(u,X)$ projection gives exactly probability $\nu$ for $u_1=0$, $X\ne0$, $x=0$ in one coordinate. These necessary events are independent across coordinates under that projection.

**Attainment.** For each scalar start with $u_1=0$, use units of probability $Q^{-8}$. The genuine law assigns weight one to each $(X,0)$ and weight $Q^4$ to each $(0,Y)$ with $Y\ne0$. For every nonzero $X$ having constant zero, transfer one unit from each left entry to the corresponding right entry.

| From | To |
| --- | --- |
| $(X,0)$ | $(X,eh)$ |
| $(0,eh)$ | $(0,0)$ |

There are $Q^3-1$ transfers, so no weight becomes negative. The multiplication test still passes since $Xeh=0$. Both stated projections are unchanged. Every necessary event now causes failure. Leave other starts alone and take independent copies.

Step 2 is unchanged. At step 1 even counting only the starts with $u_1\ne0$, where $X$ is uniform given $u,Y$, gives at least $r$ for both normalized entropies. This suffices since $r\ge1-33r/32$ for $Q\ge33$. The extremal probability therefore tends to one at any fixed allowed field size, although its one-coordinate value is small. The example preserves either argument separately and changes the conditional law of the first jet given the second.

## Effect on the proof and reproduction

The [forward construction][forward] supplies the required distribution. The [splitting][split] uses only point zeros. The [rank and defect estimate][use] consumes the stored inequalities. None tries to recover polynomials from an arbitrary family. The separate [grid range issue 56](../../tensor-rank/Grid.md) creates no problem here.

[Lean](LiftCheck.lean) checks the vector choices, the impossibility of a zero dot product for polynomials of any degree on the chosen line, and the two integer inequalities for the block count. [Python](lifts.py) checks all starting triples and the exact mass transfers over five small prime fields, then the rational surpluses at three admissible sizes. The small fields test algebra only. The restriction to the line, the entropy proof and the comparison with the source are written arguments. There is no claim of a Lean formalization of the distribution or a full upstream rebuild.

With Lean 4.34.1 and Mathlib on the search path, compare [Lean output](LiftCheck.log) and [integer and rational checks](lifts.log).

~~~sh
lean -j1 -DautoImplicit=false LiftCheck.lean | diff -u LiftCheck.log -
python3 -B lifts.py | diff -u lifts.log -
~~~

[degrees]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L11-L18
[data]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L32-L40
[jet]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Taylor/Jets.lean#L17-L29
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L68-L87
[sweep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L50
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L35-L70
[forward]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L87-L123
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L19-L27
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L30-L65
