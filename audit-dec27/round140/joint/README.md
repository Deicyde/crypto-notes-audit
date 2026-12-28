# Note 140 · How many queries and rounds can one family force?

For [Theorem 9.1(c)][paper], write $h=\min(A,B)$. Take $A,B\ge2$. One ordered family has **exact deterministic query complexity $AB-h+1$** and **requires $h$ rounds even with the full $AB$ queries**. Compared with the separate upper bounds, this leaves an additive $h-1$ query gap. It does not establish simultaneous equality at $AB$ for arbitrary ordered families.

For **two labels**, exact equality in the query bound rules out the proposed simultaneous example. If unrestricted deterministic complexity is $AB$, then **one round of at most $AB$ queries suffices**. [Exact.lean](Exact.lean#L114-L151) proves this obstruction for the original [formal separation predicate][lean]. It covers the paper's ordinary disjoint pair and lets the two other functions be arbitrary within the original hypotheses. Neither result changes the validity of the published theorem.

The same near-equality and all the query costs below hold with [just three ordered labels](three.md).

## Why two labels behave differently

Order the labels $0<1$. Consider a conflict when $a_0$ and $b_1$ are both nonzero somewhere in the current subcube, possibly at different points. Without a conflict, at most one index is active and a constant leaf is sufficient. During a conflict take an original support certificate for $a_0$ at a surviving point and read its still-free coordinates. The [maximal monomial argument][proof] decreases the remaining degree bound of $b_1$ by at least one while there is a conflict. Thus the tree uses at most $B$ batches of size at most $A$.

If every separator requires at least $AB$ queries in the worst case, this particular tree has a path using all $AB$. Equivalently its worst cost exceeds $AB-1$, since costs are integers. Each of the $B$ batches then reads a full original certificate of size $A$, disjoint from all earlier batches. Let $W$ be the union on this one path.

Every maximal monomial $F$ of the **original** $b_1$ hits **every** one of these certificates. Indeed, starting at a certified point we can change only coordinates in $F$ to make $b_1$ nonzero by [the original lemma][mono]. Disjointness means some certificate coordinate must change. The $B$ distinct hits in $W$ exhaust $|F|\le B$, so $F\subseteq W$. This argument uses the certificate chosen **before** the final answers. The last answers can make $b_1$ vanish. No monomial has to survive them.

Read the same $W$ on every input. A remaining conflict would have a restricted maximal monomial hitting a still-free certificate coordinate. Each such monomial extends to an original maximal monomial, all of which lie in $W$. This contradicts freeness. Thus the fixed batch separates. In Lean, [grow_or_save](Exact.lean#L47-L95) proves the alternative recursively. A short batch buys a strict saving. Otherwise one can either combine cheaper subtrees for all answers, or use one child to grow a set that charges every hitting set. [trapped](Exact.lean#L97-L112) gives the inclusion in $W$. The two-label restriction matters because an earlier certificate is guaranteed to hit only monomials of **later** functions.

## The ordered family

Fix an integer $m\ge2$ for the branching factor. Write $G=AB-h$. Use three independent groups of coordinates in a finite product.

* One selector $y\in\{0,1,\ldots,m\}$.
* A Boolean grid with $G$ cells. Its dimensions are $(A-1)\times B$ if $B\le A$ and $A\times(B-1)$ if $A<B$. Let $f$ indicate that every row contains a one, and $z$ count all-zero rows.
* A full $m$-ary tree of height $h$ with its root supplied by the selector. Below the root, every internal node has its own coordinate choosing one of $m$ children. When $y>0$, follow the child numbered $y$ and report the reached leaf. The $m^h$ leaf labels have both functions equal to the indicator of following that path, including the root choice. Each indicator has an $h$-coordinate certificate and degree at most $h$.

Put $s=1[y=0]$. Add two consecutive labels, yes then no, with the following functions. Order the pointer labels arbitrarily within their group.

| Condition | Order of groups | $(a_{\rm yes}, b_{\rm yes})$ | $(a_{\rm no}, b_{\rm no})$ |
|---|---|---|---|
| $B\le A$ | Grid first | $(sf,1)$ | $(s,z)$ |
| $A<B$ | Pointers first | $(f,s)$ | $(1,sz)$ |

One cell per row certifies $f$. Each summand of $z$ reads a single row. The selector costs one extra coordinate on exactly the side with room for it. The ordered disjointness condition holds within the grid by $fz=0$, within the pointers by path uniqueness, and across groups because the earlier $a$ and later $b$ require incompatible selector values.

On every input exactly one label has both functions nonzero. Any tree satisfying the [leaf condition][lean] must identify it. Conversely, on a subcube with constant label $k$, every earlier $a$ is zero throughout because $b_k$ is everywhere nonzero there, and every later $b$ vanishes because $a_k$ is everywhere nonzero. Thus identifying this label suffices, even for the two-witness definition of activity.

## Exact cost at every round limit

Let $L(j)=1+m+\cdots+m^{j-1}$ with $L(0)=0$. Let $F_r(k)$ be the minimum of $\sum_i L(d_i)$ over $r$ nonnegative integers summing to $k$. Its minimum uses sizes differing by at most one because the successive costs are $m^j$. This is the [pointer bound](../Balanced.lean). For the combined family write $Q_r$ for worst-case query cost minimized over trees making at most $r$ rounds. Then

$$
Q_1=G+L(h),\qquad
Q_r=\min_{1\le d\le h}\{L(d)+\max(G,F_{r-1}(h-d))\}\quad(r\ge2).
$$

Every coordinate is relevant somewhere, giving the first equality. For the second, query the top $d$ pointer levels, including the selector, in batch one. If $y=0$ read the grid in one batch. Otherwise finish the pointer path with balanced batches.

For the matching lower bound every input path has to query the selector because changing just it changes the answer. Move that query to batch one if needed and use its stored answer when the original algorithm requests it. This never increases the cost or rounds. Let $q$ count the first batch's distinct pointer queries including the selector.

* On $y=0$, answer zero in each row until the last unread cell, then one. Any incomplete row can still be all zeros or contain a one. This costs all $G$ grid queries on some path, including any made speculatively in the first batch. Hence the worst cost is at least $q+G$.
* Restrict to $y>0$ and fix the grid. In each batch answer every newly queried pointer by choosing a child whose subtree has the fewest freshly queried descendants from this batch. If a batch hits $j$ new nodes on the final path, it contains at least $L(j)$ new queries. Starting with the first hit, the chosen child contains at least $L(j-1)$ by induction, so all $m$ child subtrees cost at least that much each. This [batch argument](../Batch.lean#L71-L130) allows queries at disconnected depths and speculative queries made before the relevant ancestor is known. All $h$ path nodes must eventually be read since changing an unread one changes the output. If the first batch hits $d$ path nodes, then $q\ge L(d)$ and at least $F_{r-1}(h-d)$ further queries are needed on this path.

The first batch is fixed before any answers, so the same $q$ is charged in both cases. This proves the formula. For example $A=B=4$, $m=3$ and $r=2$ give $Q_2=14$, even though the grid with selector needs only 13 and the pointer restriction only 8.

For $r\ge h$ the optimum is $1+G$, attained by reading the selector first and following one path, or reading the grid. This also gives unrestricted deterministic complexity. Choose $m=G+2$. Fewer than $h$ rounds force at least $m+h-1=AB+1$ pointer queries since one batch has at least two hits. For $2\le r<h$ the exact cost is $F_r(h)$ because the balanced schedule with a shortest packet first leaves a later packet of size at least two, costing more than $G$. For $h=1$ the ordinary grid already needs $AB$ queries in its sole round.

## Reproduction and limits

With Python 3.10+, elan and the pinned Mathlib environment, set `repo` to the absolute path of the checkout and run from this directory.

~~~sh
here=$PWD
cd "$repo/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$here/replay.sh" "$repo" > "$here/replayed.log"
cmp "$here/replayed.log" "$here/verified.log"
~~~

The [runner](replay.sh) reuses [the source extraction](../upper/extract.py) and [upper-bound proof](../upper/Upper.lean). It checks [16 Lean axiom reports](expected.log), including five for the two-label proof. The ordered construction and cost formula are mathematical arguments, with [independent finite checks](check.py). The script evaluates the functions on every input in four small cases, checks all proposed certificates against all extensions, expands the $b$ functions in coordinate indicators and checks ordered disjointness. It tries **every** first query set for the two-round optimum, including those omitting the selector. For each answer cell the exact final batch consists of coordinates sensitive somewhere in that cell. Necessity follows by changing one coordinate and sufficiency by connecting points one free coordinate at a time. The [output](expected-python.log) also records the arithmetic schedule checks. See the [fresh replay](verified.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/supports.tex#L5-L18
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/supports.tex#L20-L43
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/DisjointSupports.lean#L25-L60
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/DisjointSupports/Monomials.lean#L54-L109
