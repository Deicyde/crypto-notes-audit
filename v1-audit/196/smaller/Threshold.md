# Note 196 · Does the missing range affect the diameter bound?

**The diameter bound survives without the disputed estimate.** We removed the five Lean declarations that turn a bound on the sum of the level contributions into the original doubling estimate. Lean then checked a second proof with the threshold coefficient reduced from 1,000,000 to 4,096. It proves the original directed and Cayley graph bounds, including the finite range. It also proves the original whole-group conclusion for the larger class of inputs.

[Finding 63](../../../findings-62-65/Levels.md) concerns a comment about division by a binomial coefficient. Above level $t$ the denominator is zero and the numerator can be positive. The [actual Lean lemma][levels] bounds a product. Its [original use][old] is restricted to $1\le k\le t/4$, where division would be safe. We checked whether that distinction could conceal a dependence elsewhere in [Theorem 1.1][main].

## How much of the range is real?

Write $a_t$ for the [sum of squared transition probabilities][def] on ordered tuples of $t$ distinct points. A law mixes $t$ points when $t\le n$ and $a_t\le2$. The [paper][paper] and the [formal threshold][def] additionally require $2\le t\le n$ and $t\log t\ge10^6\log^2 n$. The doubling theorem also requires $3t\le n$.

| Conditions | First admissible $n$ | First $t$ at that degree |
| --- | ---: | ---: |
| Original threshold alone | 16,626,509 | 16,626,509 |
| Original doubling theorem | 57,092,403 | 19,030,801 |
| Revised threshold alone | 43,774 | 43,774 |
| Revised doubling with $3t\le n$ | 162,282 | 54,094 |
| Revised estimate with $17t\le8n$ | 107,889 | 50,771 |

These cutoffs concern mixing hypotheses. The diameter theorem itself covers **every** $n\ge3$ by [using a separate finite-group bound][small]. For example, at $n=2^{20}$ the original threshold admits no $t$. The revised one starts at $70{,}513$. At $t=131{,}072$ the new doubling estimate applies to the next $133{,}857$ points. These hypotheses have witnesses. The uniform laws on the symmetric and alternating groups both mix that many initial points by [transitivity][transitive]. A nonuniform example on the full symmetric group is a mixture of its uniform law and the identity point mass with weight $1/\sqrt{(n)_t-1}$ on the latter, where $(n)_t$ counts the tuples. Expanding the squared transition matrix entries gives $a_t=2$ exactly.

[degree.py](degree.py) certifies the [integer cutoffs](degree.log) with rational intervals. For $n\ge dt$ the smallest possible right side occurs at the least allowed $n$. Relax the integer condition to $n=dt$ first. For $t\ge3$ the derivative of $t\log t/\log^2(dt)$ is positive, since $1+1/\log t-2/\log(dt)>0$. Check $t=2$ separately and round $dt$ upward at each candidate. The logarithm bounds use 30 terms of the series for $2\operatorname{arctanh}((x-1)/(x+1))$ on $[1,2]$ with a geometric bound on the tail.

## The alternative proof

For the original $r=\lfloor t+t\log t/(40\log n)\rfloor$, and **two possibly different laws**, [Lean checks](Revised.log#L352-L361)

$$
a_r(\mu_1*\mu_2)\le 1+\frac r{t^2}+\frac1{n^4}
\quad\text{if}\quad t\log t\ge4096\log^2n,\quad
2\le t,\quad 17t\le8n,\quad a_t(\mu_i)\le2.
$$

The [previous written estimate](../../../findings-62-65/Levels.md#a-nearly-sharp-bound-for-the-whole-step) has a smaller remainder on the original domain. The gain here is the larger domain and the checked implication back to the main theorems.

1. [Compare copies](Ratio.lean). For $1\le k\le t/4$ and $2r\le3t$ we prove $t^2\binom rk\le r\binom tk^2$. The base case is equality. The step follows from $(r-k)(k+1)\le(t-k)^2$ when $k+1\le t/4$ and $r\ge k$. If $r<k$ the next left side is zero.
2. [Sum before bounding](Aggregate.lean). For the positive definite comparison law $\nu$, write $T_t$ for its expected number of fixed tuples. By the [level expansion][levels], $T_t-1=\sum_{k=1}^n \binom tk b_k$, with $b_k\ge0$. Squaring the law makes each trace at most $b_k^2$. Thus the low levels together cost at most $(r/t^2)(T_t-1)^2$. No pointwise quotient is needed. The other levels contribute at most $e^{-j/9}(T_{t+j}(\nu^2)-1)$ by the original [shortening estimate][high].
3. [Control the longer tuples](Limits.lean). Set $u=t\log t/\log n$ and $j=\lfloor u/16\rfloor$. The reduced threshold gives $\log t\ge10$, $u\ge4096\log n$ and $u\ge200\sqrt t$. A tangent bound for $\log x$ at 16 gives $1+\log t\le t^{1/4}$. For the [entry cost][entry] $D=n^2(et)^{t^{1/4}}$ this gives $\log(4n^4D)\le\log4+6\log n+\sqrt t\le u/153\le j/9$. Since $T_t\le2$, adding entries therefore costs at most $e^{j/9}/n^4$. The condition $17t\le8n$ ensures $2(t+j)\le n$ throughout.
4. [Return to directed products](Finish.lean). The [comparison lemma][compare] selects one of the two input laws and uses the distribution of $g^{-1}g'$ for independent draws from that law. This is where inverses enter the analysis. The words still use only original generators and rests. The [iteration][iterate] and the [whole-group step][whole] can now use the reduced threshold. [Recover.lean](Recover.lean) extracts the original conclusions as stated.

## Three checks on the surrounding argument

* **Starting the walk.** [Initial.md](Initial.md) gives generating sets in both groups for which the uniform walk fails the first test long after every permutation has a short word. At degree 20 it can take 12,824,642 steps to mix a single point while every word can be shortened to at most 190 letters. The [source selects a smaller set][start].
* **Using different factors.** [Score.md](Score.md) gives two laws that each become uniform in two steps. Alternating them for four steps still gives the identity more than twice its uniform probability, with zero sign bias. This occurs under the original threshold. It tests the distinction in [finding 64](../../../findings-62-65/Walk.md) between a walk and its inverse-comparison law.
* **The last step.** [Range.md](Range.md) shows that six factors mixing a third of the points cannot give the required $O(1/n)$ error, even with full support and strict mixing. Seven suffice for that family. The proof uses $2^{42}$ factors. The same review checks the quantifiers of the logarithmic-threshold question and its affine obstruction.

## What this establishes for the diameter

Put $L=\log n$ and $H=\log L$. [The revised Lean proof](Revised.log#L374-L379) gives the directed length bound $\exp(20481 L^3/H)$ for all sufficiently large degrees. It uses $t=\lceil4096 L^2/H\rceil$ and the source’s $n^{5t}$ estimate. The constant for all $n\ge3$ still involves the unspecified finite cutoff. The [earlier all-degree calculation](../README.md) is separate.

A written refinement combines the new threshold with the independent directed-walk estimate in [Initial.md](Initial.md). For fixed $\delta>0$, take $t=\lceil(2048+\delta)L^2/H\rceil$. Then $t\log t/L^2\to4096+2\delta$, and the logarithm of the required length is at most $(2t+2+31H)L$ eventually. Dividing by $L^3/H$ gives the same limit. Thus **any coefficient strictly above 4,096 suffices eventually**. This last refinement has not been checked in Lean. The asymptotic order is unchanged, and the logarithmic threshold remains open in this audit.

## Reproduction and scope

Run `sh replay.sh /absolute/path/to/crypto-notes` with Lean 4.34.1 through elan and an absolute `LEAN_PATH` for the corresponding compiled Mathlib and dependencies. [The script](replay.sh) compares [Original.log](Original.log), [Revised.log](Revised.log) and all four Python transcripts. [The collector](collect.py) reads the pinned [subgroup module][subgroups] and its imports. It groups 89 Lean files into sections. The two runs share 77 input files, then compile 12 more bodies with the indicated changes in the second run. This covers the main diameter and mixing proofs. It does not rebuild the separate affine, divergence or numerical example modules.

[The dependency check](Trace.lean) follows proof values in the GroupDiameter namespace. For the directed bound, Cayley graph bound, doubling, whole group, diameter from mixing, Jordan bound and conditional result it finds respectively 45, 46, 17, 29, 34, 33 and 14 selected dependencies in each version. For each of the first six, five old declarations disappear and five new ones take their place. The conditional result has the same dependencies throughout. Its premise supplies the mixing result directly. The 50 original and 57 revised axiom checks use only `propext`, `Classical.choice` and `Quot.sound`. The counts cover only declarations selected for the comparison.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L7-L17
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L39-L63
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L45-L64
[levels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Levels.lean#L42-L61
[old]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L19-L32
[high]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Doubling.lean#L35-L51
[entry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/AddingEntries.lean#L17-L29
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L68-L82
[iterate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Third.lean#L27-L51
[whole]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/WholeGroup.lean#L97-L133
[small]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L76-L110
[transitive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L16-L22
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/FewPoints.lean#L128-L153
[subgroups]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Subgroups.lean#L29-L66
