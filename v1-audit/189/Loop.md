# Note 189 · A fixed three-edge loop tests the entire reduction

**On the complexes used for [Corollary 1.3][paper], one can always fill the loop $0,3,4,0$ by exactly 3,321 signed triangles. No algorithm can decide for all these complexes whether the loop bounds a continuous disc.** Even allowing an arbitrary positive number of trips around the loop gives the same decision problem. On the contractible outputs there is no computable bound in terms of input size on the number of triangles needed in a disc filling, even if triangles that collapse to an edge or vertex are free.

We tested whether the [integral acyclicity predicate][defs] and the particular [triangulation][tri] could let a decision procedure bypass the group problem. The answer is no. The gap between filling by a chain and filling by a disc persists on this one named loop. We also give a uniform bound for **every** integral cycle in the reduction.

## Use the exact outputs

Fix a group $Q$ on two generators with two relators $R$ and unsolvable word problem, as supplied by [Theorem 1.1][word]. This is an existence argument. The proof does not need the numerical code of a particular universal presentation. Use the [two freely reduced relators][list] produced on input $w$. Call their discs $D_1,D_2$ in **list order**, even though the right fold attaches $D_2$ first. With $n=182$ from [the parameter formula][sizes], the [two relations][relators] read

$$
r_1=p^{-2}t^n p^2 t^{-(n+1)},\qquad
r_2=(p W(t,p^2))^3p^{-2}.
$$

There is also a route without fixing an undecidable group. For an arbitrary pair of relators $R$ on two generators, test each of the two generators as $w$. Both answers are positive precisely when the group presented by $R$ is trivial, contradicting [Corollary 1.3 for two generators][main] if there were an algorithm.

In the [original rose][rose], $p$ is $0,1,2,0$ and $t$ is $0,3,4,0$. Each occurrence of a letter traverses three edges, and each boundary edge contributes [three triangles][disc]. The first relator is reduced and has $2n+5=369$ letters. Its disc has $9\cdot369=3321$ triangles. The second is nonempty since its signed exponent of $p$ is one. In fact $W$ is a product of conjugates of [commutators][layer], including the [middle word][middle] built from a [double commutator][test]. Both exponent sums of $W$ are zero. These assertions survive the two free reductions and the substitution of $p^2$ for the second letter.

With the attaching walks used as orientations, the two disc chains have boundaries $-t$ and $p$ as integral edge chains. This also proves acyclicity directly. Relative to the rose, each attached disc contributes just one relative homology generator in degree two. Its interior has no identifications, since the new ring vertices separate different occurrences even on a repeated edge. The connecting map to the rose's first homology is an integral isomorphism by the displayed boundaries. The complex is connected. There are no three-simplices, hence **every integral one-cycle has a unique two-chain filling**. For $r$ trips around $t$ this filling is $-rD_1$.

## Could a nontrivial output kill a power of the loop?

Write $a=p^{-2}tp^2$, so $a^n=t^{n+1}$. If $t$ has finite order $m$, the orders of the two sides are $m/\gcd(m,n)$ and $m/\gcd(m,n+1)$. The gcds coincide and so are both one. Thus $a$ and $t$ generate the same cyclic group. They commute, and every layer and the middle of $W$ vanish. The second relation gives $p=1$ and the first then gives $t=1$. This reasoning needs only $t$ to have finite order. The ambient group may be infinite.

The [actual reduction][branch] makes the group trivial exactly when $w=1$ in $Q$. The presentation complex has that fundamental group by attaching the two discs to the rose. The [formal group criterion][criterion] and [contraction theorem][space] give the same triviality test. Thus the following are equivalent on the output.

* Some positive power of $t$ bounds a disc.
* The single three-edge loop $t$ bounds a disc.
* The complex is contractible.
* The input word is trivial in $Q$.

Even genus one already gives the opposite behavior. The first relation alone gives $p^{-2}t^{nr}p^2t^{-nr}=t^r$ for every positive $r$. This commutator gives a map of a once-punctured torus with boundary $t^r$ into the rose and $D_1$, for either answer. One can attach an annulus realizing the word equality to the standard commutator boundary.

## A disc must use the triangles that cancel out

Every continuous filling of $t^r$, $r>0$, covers the whole complex. Missing an interior point of either disc would permit retracting that punctured disc onto its boundary, leaving just the other relation.

* Without $D_1$, the exponent of $t$ maps the remaining group to the integers and detects $t^r$.
* Without $D_2$, let $t(x)=x+1$ and $p(x)=\sqrt{182/183}\,x$ on the real line. The first equation holds and $t^r$ acts by a nonzero translation.

The image is closed, and the interiors of the two discs together are dense since the first walk traverses both petals. In a simplicial filling, orient the domain coherently and push its triangles forward. The resulting chain is the unique filling $-rD_1$. Each triangle of $D_2$ has signed count zero yet must be covered, so needs at least two opposite preimages. If $A$ counts nondegenerate triangles, then

$$
A\ge3321r+2\,\#\{\text{triangles in }D_2\}.
$$

In fact **no computable upper bound** works on the positive instances, even after minimizing over $r$. Otherwise compute such a bound $B$ from the complex's size and try $1\le r\le B/3321$. Use one generator per unoriented edge, taking reversal to inversion, and a length-three relator per triangle. A simplicial disc with $A\le B$ gives a diagram of area at most $B$ for the edge word $t^r$. The degenerate faces read freely trivial words. Conversely any such diagram proves nullity in the complex by sending each oriented edge to a based loop using fixed paths to its endpoints. A null-homotopic edge loop has a simplicial filling by relative simplicial approximation. We take boundary subdivisions to trace each original edge once, allowing pauses at vertices. These pauses give empty words, so the boundary still reads exactly $3r$ letters.

The diagram search is finite. In a planar van Kampen diagram with at most $B$ triangular faces and exterior walk of length $3r$, twice the number of edges is at most $3B+3r$, including both sides of bridges. Enumerate connected plane maps of that size with edge labels and check their face and exterior words. This would decide the equivalent conditions above. This argument concerns the number of faces counted with multiplicity. The image alone fits inside the original finite complex.

## Can the chain calculation itself hide unbounded coefficients?

For any integral one-cycle $z$ on these complexes, its unique filling $c$ satisfies

$$
\max_\sigma |c_\sigma|\le630\sum_e |z_e|.
$$

The uniform constant includes arbitrary pairs $R$ of arbitrary lengths. Here are the computation and the geometric argument.

**Prefix ranges.** The following intervals bound the two signed exponent sums on every prefix, including before free reduction. See the [letter substitutions][original], [layer list][relations], [shifts][layer] and [outer word][outer].

| Word | $p$ | $t$ |
|---|---|---|
| $r_1$ | $[-2,0]$ | $[-1,182]$ |
| $r_2$ | $[-611,613]$ | $[-1008,249]$ |

For each coordinate store the final sum $s$ and prefix interval $I$, including zero. Concatenation of $(s,I)$ and $(t,J)$ gives $(s+t,\operatorname{hull}(I\cup(s+J)))$. Inversion gives $(-s,I-s)$. All substituted input letters are products of commutators or their inverses, with final sum zero. Consequently the hull for the two letters and their inverses bounds any concatenation. Use this one hull for $w$ and both relators of $Q$, then evaluate the fixed 305 layers using the two rules. [The script](fill.py) performs this finite computation. Cancelling adjacent inverse letters can only discard prefix values.

**Recover one coefficient at a time.** Give the rose an antisymmetric integer edge function, supported on $3\to4$ with value $-1$ for a target triangle in $D_1$, or on $1\to2$ with value $1$ for a target in $D_2$. Its sum along the two attaching walks is one on the chosen disc and zero on the other.

In either disc write $x_i$ for the successive boundary vertices, $y_i$ for the ring, $o$ for the centre, $u_i$ for the value on $x_i\to x_{i+1}$ and $h_i=\sum_{j<i}u_j$. Set the values on $x_i\to y_i$, $y_i\to x_{i+1}$ and $y_i\to y_{i+1}$ to $0,u_i,u_i$ respectively. On $o\to y_i$ use $h_i$ minus an integer nearest the midpoint of the prefix range of this disc. All values have magnitude at most $\lceil1257/2\rceil=629$. Intermediate positions along a petal add no new extrema.

The oriented sum around each triangle is zero except at the last cone triangle of the chosen disc, where it is one. Move this unit to the desired triangle along a simple path of adjacent triangles in that disc. Adding or subtracting one on a shared internal edge transfers a unit between its two incident triangles. No edge is changed twice. The final edge function has magnitude at most 630 and evaluates on $\partial c=z$ to exactly $c_\sigma$. This proves the bound without deciding contractibility.

## Reproduction and scope

Run **python3 -B fill.py** and compare [the transcript](fill.log). In addition to the uniform interval computation, the program expands the actual word rules for the source group given by two empty relators and tests the empty word and the first generator. The freely reduced second relators have lengths 2,157,709 and 16,398,109. The script checks the oriented collar, triangle adjacency and cochains on the full first disc and two smaller test walks. It does not allocate the two large complexes.

With the pinned Mathlib dependencies on the search path, run the following and compare [the axiom report](Order.log).

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Order.lean

[Lean](Order.lean) checks the power identity, the finite-order commutation argument and the resulting vanishing assuming the word vanishes on commuting letters. The linked word definitions verify that last hypothesis by inspection. The geometric and computability arguments are by hand. No full rebuild of Note 189 was run.

[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Definitions/Complexes.lean#L13-L35
[tri]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Topology/PresentationComplex.lean#L21-L26
[word]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Main.lean#L22-L34
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Main.lean#L42-L65
[list]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Algorithms.lean#L93-L106
[sizes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Words.lean#L19-L28
[rose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Topology/PresentationComplex/Rose.lean#L96-L129
[disc]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Topology/PresentationComplex/Discs.lean#L18-L31
[layer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/LongWord.lean#L114-L124
[middle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Words.lean#L43-L51
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Relations.lean#L23-L26
[branch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Triviality.lean#L23-L45
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Topology/PresentationComplex.lean#L89-L115
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Topology/Contractible.lean#L30-L55
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Product.lean#L23-L30
[relations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Relations.lean#L41-L49
[outer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Encoding/Words.lean#L30-L55
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/tex/balanced.tex#L19-L21
[relators]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000189-two-relators-undecidable/lean/TwoRelators/Definitions/Presentations.lean#L19-L26
