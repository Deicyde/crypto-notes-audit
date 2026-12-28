# Note 178 · Which degree bound reaches the graph solver?

**[Corollary 1.4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/intro.tex#L26-L42) passes.** Its [formal test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L43-L60) computes the parameter from the first graph. The bound applies even if the second graph has much larger degree. The extra input to the restricted string solver in [finding 13](../guess178/README.md) introduces no extra promise for either graph. We checked where the proof needs the degree and where it needs symmetry.

Two distinctions matter. First, the intermediate group on the vertices reached so far can be small enough even for graphs of arbitrarily high degree. We give an exact test for each update. Second, the component step uses a property that can fail on the two-vertex directed graph with one arc. The stated graph inputs are undirected.

## The actual interface

The [paper's reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/degree.tex#L38-L44) labels edges at each frontier vertex with $d$ slots and applies Theorem 1.3. Lean [reads rows of the adjacency matrix instead](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L5-L41). Reading the whole set of rows allows the algorithm to use the actual patterns of neighbors they share.

The [exported proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L74-L86) computes $d=\max(2,\Delta(X))$. It supplies the degree bound on $X$ and symmetry of $Y$ to a [procedure for the whole isomorphism coset](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Algorithm.lean#L75-L105), then tests nonemptiness. Inside a component the [matrix solver](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Algorithms.lean#L100-L119) requires the group induced on the reached vertices to be in $\Gamma_d$. The unreached vertices can still have their full symmetric group. Applying the restricted string theorem directly to that whole group would be unjustified.

## An exact test at a nonempty update

Fix the source root $v$. Let $D$ be the rows already read, $R$ the vertices reached from them together with $v$ and $D$, and $R'$ the corresponding set after reading the rows of $R$. For every $b\notin R$, form its incoming column on $R$,

$$C_R(b)=\{a\in R:X(a,b)=1\}.$$

The new vertices are exactly the ones outside $R$ with a nonempty column. Group those vertices by identical columns. Write $m_C$ for the size of the group for column $C$.

Suppose the [old layer invariant](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L31-L41) holds at $d\ge2$ and the next set of isomorphisms is nonempty. Then the new action on $R'$ is in $\Gamma_d$ **if and only if**

$$
 m_C\le d\quad\text{for every nonempty column, allowing }m_C=4\text{ also at }d=3.
$$

Here is the reason. The [update](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L65-L108) identifies the new subgroup as the old permutations preserving every row of $R$ under simultaneous row and column permutation. Restrict its action on $R'$ to $R$. The image is a subgroup of the old induced group. The kernel is exactly

$$\prod_{C\ne\varnothing} S_{m_C}.$$

In one direction, fixing the old vertices pointwise forces every outside vertex to keep its column. In the other direction, every transposition within a column was free in the old group. Each still preserves the newly read rows. These transpositions generate the whole product independently. In the action on **all** vertices there is also a factor for the empty column. It disappears after restriction to $R'$. If a trial has no solution the algorithm stops and needs no new group.

The class is [closed under sections and extensions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L120-L138), so the condition reduces to each symmetric factor. For $m\ge5$ the simple alternating group of order $m!/2$ cannot embed in $S_d$ if $d<m$. The [simple-section criterion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L28-L52) excludes it. For $d=2$, a cyclic group of order three is already an obstruction in $S_3$. For $d=3$, the chain through $A_4$, the normal Klein four group, a subgroup of order two and the identity gives factors of orders $2,3,2,2$ in $S_4$. This explains the only exception.

Every nonempty column class lies in one row's neighbor set. Consequently the original degree bound implies the required condition at every step. This is exact for the **intermediate invariant**. An oversized class need not survive later row tests and implies no hardness result about the final graph.

## What the component proof needs

The source defines [components](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L20-L29) by forward reachability. Write $F_X(v)$ for this set, including $v$. A rooted match maps $v$ to $z$ and checks the entire rows of $F_X(v)$. A local match maps $F_X(v)$ onto $F_Y(w)$ and checks both endpoints inside these sets.

* **Whole graph.** For any two directed graphs, a permutation is an isomorphism exactly when it locally matches each source reach set to some target reach set. A reach set is closed under outgoing arcs. A local match therefore preserves the full rows of the source set, since the entries outside are zero on both sides. Conversely a global isomorphism maps each reach set onto the reach set of the root image. This proves the [semantic equivalence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L168-L178) without symmetry.
* **Trying images of a root.** A rooted match always [maps the reach sets onto each other](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L135-L146). To obtain the particular local match for $w$, the exact filter is $F_Y(z)=F_Y(w)$. The [source rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L148-L166) tries every $z\in F_Y(w)$. This is correct for all source instances exactly when reachability in $Y$ is reversible. For necessity take $X=Y$, the identity and $v=z$. If $w$ reaches $z$ but $z$ cannot reach $w$, the identity passes the rooted test but fails to map onto $F_Y(w)$. The single arc $0\to1$ with $w=0,z=1$ suffices.
* **Combining answers.** The [shared algorithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PermGroups/DisjointUnions.lean#L123-L137) requires the source pieces to cover and the target pieces to be pairwise disjoint. The family of distinct forward reach sets is disjoint exactly when reachability is reversible. If $w$ reaches $z$, the sets meet at $z$ and must coincide. Conversely reversibility makes the reach sets equivalence classes. Undirected adjacency gives this immediately. A directed cycle also satisfies it.

## Consequence for the running time

Here is a variant under the same Schreier and Grohe–Neuen–Schweitzer assumptions. For each weak component of $X$, require a root reaching the entire component. At each of its successive layers record the largest nonempty column multiplicity above, with a four charged as three. Choose a root minimizing the maximum, take the maximum over components and clamp to at least two. Call the result $d_*$. Empty lists have maximum zero.

One can compute the **full isomorphism coset** against arbitrary $Y$ in time $n^{O(\log d_*)}$ for $n\ge2$. All root choices and their scores can be found by polynomially many scans of $X$. In the [rooted loop](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Algorithm.lean#L32-L70), strengthen the invariant by recording that $D$ is an iterate of the reach update from the empty set. This matters because the original invariant alone allows other row sets. The extra condition holds initially and is preserved by the update. The kernel calculation supplies the new group condition on each such iterate and the remaining invariant fields are unchanged. The parameter is available when each matrix call is made.

Use disjoint weak components on both sides. For each pair choose the minimizing source root and try precisely those target vertices that reach their entire target component. An empty set of candidates means no local match. Closure under outgoing edges proves the filtered rule for these pieces as well. The union is the full local coset, so the [same union and component procedures](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Algorithm.lean#L79-L105) apply. Reachability can be computed by at most $n$ rounds of scanning adjacency rows. The polynomial work for all these trials and component pairs preserves the bound. The empty graph and the single-vertex case are immediate.

Every undirected graph qualifies. For a complete binary tree of height $h\ge1$, add **any** edges between leaves. From the tree root, distances stay unchanged. At each step the new columns are pairs of siblings distinguished from other pairs by their parent, giving $d_*=2$. With a clique on the leaves the maximum degree is $2^h$. This variant uses a different root selection and budget from the formal exported machine. Its faster bound on this family is a written consequence.

## Reproduction and limits

Run `sh replay.sh` here with Elan, Lean 4.34.1 and Python 3. The [runner](replay.sh) compares [16 dependency reports](expected.log) and the [finite output](check.log).

* [Directed.lean](Directed.lean) checks the directed identities and the one-arc failure for permutations expressed as bijective functions.
* [Kernel.lean](Kernel.lean) proves the column equivalence, free transposition argument and exact orbits under the stated premises.
* [check.py](check.py) checks all loopless directed graph pairs and permutations through three vertices, all loopless directed graphs and row sets on four vertices, and two tree experiments.

These files use Std. They do not import the original Mathlib modules. The group and complexity arguments, the strengthened loop invariant and their transfer to the upstream code are written proofs. The original theorem concerns simple graphs, for which the directed failure cannot arise.
