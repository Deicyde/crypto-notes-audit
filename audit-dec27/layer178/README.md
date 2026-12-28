# Note 178 · Exactly when the next group meets Corollary 1.4's requirement

**The original degree promise is sufficient.** Lean now checks the necessary and sufficient condition for the row update, including the exceptional case of four identical columns at parameter three. The proof uses the source's own layer predicate. We also checked the precise reachability condition on the other graph. No extra degree assumption on that graph is needed.

The [paper][paper] introduces labels for edges. The [formal reduction][algorithm] reads entire adjacency rows instead. Our [earlier comparison](../rows178/README.md) gave a mathematical explanation and finite tests. Here we prove the equivalences on the original definitions. These statements concern the proof of [Corollary 1.4][statement]. They do not change its assumptions on the classification results or the claimed running time.

## Parameter at a successful update

Let $D$ be the set of rows read, $R$ the [reached set][layer] including the root and the out-neighbors of $D$, and $S$ the reached set after reading $R$. Take any old layer satisfying its invariant at $d\ge2$ and any actual solution of the [next matrix instance][update]. For each $b\in S\setminus R$ put

$$
T_b=\{q\notin R:\ X(a,q)=X(a,b)\text{ for every }a\in R\}.
$$

[Exact.lean](Exact.lean) proves that the updated layer satisfies the entire invariant at the **same** $d$ if and only if

$$
|T_b|\le\begin{cases}4 &d=3,\\ d &d\ne 3\end{cases}
\quad\text{for every } b\in S\setminus R .
$$

An empty solution set terminates that branch and is outside the equivalence. The zero incoming column is also excluded. Vertices in it have not been reached. The test applies to directed rows as well.

[LayerTest.lean](LayerTest.lean) obtains the structural fields by temporarily enlarging $d$ to at least the vertex count and applying the source update. The resulting group bound at that larger value is discarded. Write $K$ for the actual updated subgroup and $F$ for the elements of $K$ fixing $R$ pointwise.

* On $R$, the new group induces a subgroup of the old action. That action already lies in [the required class][gamma].
* Outside $R$, the orbit under $F$ is exactly $T_b$. Fixing the old vertices forces column equality. Conversely any swap in a class is allowed by the old freedom condition and preserves the new rows. Induction on swaps gives the entire symmetric group there.
* For necessity, that symmetric group is a section of the updated action on $S$. For sufficiency, [the source section lemmas][sections] put each simple section in the old action or on a single orbit of $F$. Old points have singleton orbits. This proves both directions without assuming the original degree cap.

[Small.lean](Small.lean) and [LayerTest.lean](LayerTest.lean) settle the numerical condition. For $d\ge4$ the alternating subgroup and the [thickness bound][thickness] force the degree of each symmetric group to be at most $d$. At $d=2$ three points already give a subgroup of order three, excluded by divisibility. At $d=3$ the same thickness bound forces at most four points. A symmetric group on at most four points is solvable. Each simple section is therefore commutative of prime order dividing $4!$, hence acts faithfully on at most three points. This proves the exceptional allowance.

Finally, every new vertex is reached by an edge from some row in $R$. The entire class $T_b$ lies in that row's neighbor set. The theorem `recover` uses the equivalence to derive the original conclusion from the source degree bound alone. The source [entry point][entry] supplies exactly this bound.

## Where symmetry enters

[ReachTest.lean](ReachTest.lean) proves all of the following for the [actual component predicates][reach]. Write $F_Y(w)$ for the vertices reachable from $w$ in the target.

1. To map the component at $v$ onto $F_Y(w)$, a rooted match sending $v$ to $u$ must have $F_Y(u)=F_Y(w)$. This exact filter suffices for arbitrary directed data.
2. Trying all $u\in F_Y(w)$ instead works uniformly over source instances **if and only if** every reachability in $Y$ can be reversed. Necessity already follows by choosing $X=Y$, the identity and $v=u$. This is also precisely when distinct forward reach sets in $Y$ are disjoint.
3. The global equivalence with the [componentwise predicate][parts] alone holds for arbitrary directed data. It does not imply disjointness. This distinguishes the mathematical identity from the premise of the component algorithm. Ordinary undirected graphs meet both requirements.

## Replay and scope

Use absolute paths and the pinned Lean 4.34.1 toolchain.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build GraphIsomorphism.Degree.Layers
lake env sh "$AUDIT/audit-dec27/layer178/replay.sh" "$SOURCE"
~~~

[The script](replay.sh) checks the revision, builds the four audit modules in a fresh directory and compares the [21 reports](expected.log) to the [replay](verified.log). The coset rewrite and the full-row implication adapt the source proof under the [CC0 option][license]. The earlier runtime variant, full algorithm and classification hypotheses are outside these checks. The exact test concerns one successful update. It gives no lower bound on the cost of deciding graph isomorphism.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/degree.tex#L38-L44
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Algorithm.lean#L32-L105
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L43-L60
[layer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L20-L41
[update]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L65-L108
[gamma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L59-L68
[sections]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Sections.lean#L103-L159
[thickness]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L119-L153
[entry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L74-L86
[reach]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Degree/Layers.lean#L120-L178
[parts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PermGroups/Components.lean#L19-L32
[license]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/README.md#L5
