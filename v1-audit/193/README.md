# Note 193 · A hyperbolic group that is neither residually finite nor sofic

**Verdict.** We found no missing case in [Theorems 1.1 and 1.2][intro]. An independent count gives a stronger check on the key permutation argument. Under the [written hypotheses of Proposition 7.1][prop], at least $15489/23800$ of the points must be fixed, over 65%. The proposition asks for more than 0.5%. This calculation uses the upstream dimension bound. The improved estimate below is an audit argument, outside the Lean proof.

The [earlier review][old] checked the existence of the construction choices, nonnormal subgroups, nonempty fibers and strictness of the cover bound. Here we checked the correction of approximate actions, the distinction between two groups, and the passage from general metric spaces and covers to the formal definitions.

## Can the permutation correction lose too many points?

Let $n=|W|>0$. Write $a,b,h$ for upper bounds on the **fractions of points** failing the involution relation, any single commutation relation, and any single triangle relation, respectively. No common good set across all edges or triangles is assumed.

Take $P$ to be **all** points on two-cycles of $\tau$. Use $J$ to index the pairs, with a bit distinguishing the two points of each pair. Fix an edge permutation $s$, and let $C$ count failures of $s\tau=\tau s$ on $W$. A permutation of $P$ respecting its pairs can agree with $s$ except at **at most $C$ points of $P$**. Here is the extra counting step beyond the [upstream correction][pairs].

1. Let $O$ contain the points in $P$ mapped outside $P$ and $I$ the points outside mapped in. They have the same size because $s$ is bijective.
2. In either set, if $w$ commutes (meaning $s(\tau w)=\tau(s w)$), then $\tau w$ is in the same set. It cannot commute too. Otherwise $s(\tau^2 w)=\tau^2(s w)$, so $w$ and $s w$ would both have period two. Indeed the first equality and injectivity rule out a fixed point on just one side. Thus $\tau$ injects the commuting points of each crossing set into its failing points. Together the two sets supply at least $|O|$ failures.
3. Keep each point of $P$ that maps into $P$ and commutes. Its partner is also kept, since both source and image have period two. Distinct kept pairs have distinct image pairs. Match unused pairs arbitrarily. The number discarded is $|O|$ plus the failures mapping from $P$ to $P$, at most $C$.

This needs the full set of two-cycles. For $\tau=(01)(23)$, the commuting permutation $(02)(13)$ has forced defect two if only the first pair is retained. This explains why one cannot replace the more general Lean lemma for an arbitrary pairing. On the full set the local constant is sharp. Take $\tau=(01)(23)(4567)$ and exchange the first and last four points in order. There are four commutation failures and every point of $P$ leaves it.

## From pairs to the main theorem

Use the [paper’s order of traversal][order]. Lean [inverts all the permutations][invert] to change conventions. Inversion preserves Hamming distance and reverses products. Merely reading the three factors backwards could change the error.

For one triangle the corrected product differs from its target on at most $(h+3b)n$ points of $P$. Each corrected prefix permutes $P$, so each edge discrepancy contributes at most $bn$ starting points. A sheet fails if its path is open or its lamp is wrong. **Both endpoints** then disagree with the target. An open sheet can also have a wrong lamp, so $M+D$ can count the same sheet twice. Consequently $M+D\le |G|(h+3b)n$. The [dimension bound][count] gives

$$
r |G||P|/2 \le M+D,\qquad
r=\frac{119}{1024}.
$$

Here $r$ is the sum of the three [vertex bounds][rho] minus $1/2+1/8$. All points outside $P$ are either fixed by $\tau$ or moved by $\tau^2$. Thus, even if $P$ is empty,

$$
\frac{|\operatorname{Fix}(\tau)|}{n}\ \ge\ 1-a-\frac{2(h+3b)}r .
$$

* For Proposition 7.1 set $a=b=h=1/200$. This gives $15489/23800$.
* For the [soficity test][table] put $\epsilon=1/600$. The identity entry is within $\epsilon$ of the identity permutation by its square relation. The involution and commutation errors each cost at most $2\epsilon$. Two products and possibly the identity entry bound the triangle error by $3\epsilon$. Thus at least $5273/7140$ of the points are fixed. The [definition][groupdef] allows at most $1/600$ for the nonidentity element $\zeta$. The finite test includes the first two-edge products, so the second multiplication is covered. In a convention testing only products that stay in the finite set, enlarge it by all products of original entries.

## Group and space objections

**Which group?** The [presentation][presentation] imposes $\zeta^2=1$, which alone allows $\zeta=1$. The [separate argument][nontrivial] maps it to the image of the nonzero binary element under an injection. The quotient by this central subgroup is $\Lambda$, with [kernel precisely $\{1,\zeta\}$][quotient]. The [finite-kernel argument][kernel] transfers word hyperbolicity back to $E$. The Cayley graph is required to be connected, and the four-point condition holds with one constant for all quadruples. The [main proof][main] uses nontriviality for the soficity contradiction. It reaches no conclusion about soficity of $\Lambda$.

**Could the metric comparison be vacuous?** The [definition][metricdef] requires geodesics and tests every marked triangle against every comparison. A [separate construction][hinge] produces a comparison even when a side has length zero. The [specific witness][glued] also has the intended intrinsic metric. Its [distance][distance] is the supremum of increases of real functions that are 1-Lipschitz on each triangle. This equals the infimum of lengths of finite chains of within-triangle steps. One inequality follows by summing increases. For the reverse, the infimum from a fixed point is itself such a function, by appending one step. It is finite by connectivity. Each step is realized by a segment in the [model triangle][triangle], since normalized nonnegative combinations of the corners contain the segment between any two of their points. This rules out artificial long-distance shortcuts.

**Are arbitrary covers included?** The [simplicial definition][coverdef] uses noncollapsing faces and a bijection of incident faces at each lifted vertex. The [topological translation][topo] constructs a finite simplicial model over the original base for every covering map with finite fibers. If the covering space is nonempty, its homeomorphic realization has a point and hence a vertex. Maps on edges extend to the formal cochain domain by zero elsewhere. The [true-cover proof][true] therefore applies with the lifted triangulation, including disconnected covers. The margin above $1/9$ is $47/9216$.

## Reproduction and limits

Run [pairs.py](pairs.py) with Python 3 and compare [pairs.log](pairs.log). The script checks every cycle type of $\tau$ with every edge permutation through degree seven, plus the two witnesses above. At degree four it checks every ordered edge triple and both lamp values for each representative. It detects both overlapping errors and the effect of naive reversal. These are tests of the local reduction and rational arithmetic. They do not enumerate the enormous complex, reprove the dimension estimate, or rebuild Lean.

[old]: https://github.com/Deicyde/crypto-notes-audit/blob/3032361ec71e87f49dcd6d048832565989e10f31/audit-dec27/README.md#L54
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/intro.tex#L5-L29
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/sofic.tex#L4-L34
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L24-L46
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations/Pairs.lean#L62-L127
[invert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations.lean#L44-L56
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CoverCount.lean#L20-L48
[rho]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/VertexCount/LocalCode.lean#L38-L39
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations.lean#L82-L116
[groupdef]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Definitions.lean#L20-L36
[presentation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Construction.lean#L109-L150
[nontrivial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/CentralExtension.lean#L97-L120
[quotient]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Statements.lean#L73-L81
[kernel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Hyperbolicity.lean#L75-L98
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Main.lean#L19-L30
[metricdef]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Definitions.lean#L45-L70
[hinge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Tests/CAT.lean#L19-L44
[glued]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Main.lean#L65-L85
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Metric/Realization.lean#L101-L137
[triangle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Metric/Triangle.lean#L34-L52
[coverdef]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Definitions.lean#L102-L122
[topo]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Tests/Covers.lean#L178-L197
[true]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/TrueCovers.lean#L97-L116
