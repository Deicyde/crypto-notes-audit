# Note 153 · Must a hard graph exist at exactly the size used by the clique proof?

**No.** We proved in [Lean](Uniform.lean) that the unpadded graphs already imply the first half of [Theorem 1.1][main] and all of [Corollary 5.1][paper]. This matters because both published derivations pass through the same numbering, padding and logarithmic-space construction. We verified the original proofs too. The result about an **explicit** degree-three family still needs a proof of explicitness.

## How the sizes line up

A separating circuit accepts every perfect matching in a host and rejects every subgraph with a set of components containing one more right vertex than left vertices. A correct matching circuit [necessarily separates][separate]. Consider a weaker supply of hosts than in the [numbered construction][number]. For some $a>0$ and integer $L$, suppose that for each $\ell\ge L$ there is a graph of maximum degree three with **at most** $\ell$ vertices per side on which separating takes at least $2^{a\ell}$ gates. The exponent uses the requested size even when the graph is smaller. This is `AuditHosts`.

The [expander argument][expand] and [graph construction][blow] give hard instances on a torus of side $q$ once $q^2\ge m_0$. After [splitting the vertices into paths][split] there are $Kq^2$ vertices per side, for a constant $K>0$ independent of $q$. The separation lower bound is strictly greater than $2^{2q^2}$. Choose the [largest side that fits][fit]. Then

$$
Kq^2\le\ell<K(q+1)^2\le4Kq^2.
$$

Consequently $a=1/(2K)$ and $L=K+4Km_0$ work. The proof `audit_unpadded` uses the actual split graph without numbering it. [The degree check](Degree.md) explains exactly which properties survive when path edges are missing.

For general matching on $n\ge L$ vertices per side use $\ell=n$. Embed the smaller graph into the complete graph, adding independent diagonal pairs outside its image. The [projection argument][embed] does this without increasing circuit size. Thus `audit_matching` proves the exact upstream [matching lower bound][statements]. This still uses fixed pairs to fill the complete graph. It does not require the named family of numbered hosts.

## The dense case and a uniform exponent

For clique, let $2\le k\le n/2$. We choose $m$ parts of capacity $t$ and $j$ empty parts, with $m+j=k$. Put $\ell=mt$. We need

$$
m3^t+j\le n,\qquad (n/k)^k\le9^\ell.
$$

* For $n\ge3k$ use $m=k$ and $t=\lfloor\log_3(n/k)\rfloor$. Then $n/k<3^{t+1}\le9^t$.
* For $2k<n<3k$ use $t=1$ and round $k/2$ **up** to obtain $m$. This fits since $k+2m\le2k+1$.
* For $n=2k$ round down. The needed inequality is $2^k\le9^{\lfloor k/2\rfloor}$. It holds at two and three, and increasing $k$ by two multiplies the sides by four and nine respectively.

The [source proof][parts] rounds down throughout the dense range and uses $9^{\ell+1}$. Its extra one really can matter. At $(n,k)=(8,3)$ the original capacity is one and $(8/3)^3>9$. More generally, for every odd $k\ge3$ and $n=3k-1$, Bernoulli's inequality gives $(n/k)^k\ge(2/3)3^k>3^{k-1}$. The source keeps the extra one and is correct.

Our graph may have fewer vertices than available slots. Inject them into the $m$ by $t$ slots and group by row. A partly filled row needs at most $3^t$ choices. Even an empty row needs one. The [piece reduction][matching] therefore applies. [The exact count](Pieces.md) shows why choices with repeated right endpoints cannot create false cliques.

Let $s$ be the size of a clique circuit. Every edge must occur as an input. On a graph consisting of one $k$-clique and isolated vertices, deleting any edge of the clique changes the answer. Counting only the star at vertex zero gives $n\le s+1$ and $s\ge3$. Because $3t\le3^t$, the [substitution][substitute] costs at most $3\ell\le n$ additional gates. When $\ell\ge L$ we get

$$
2^{a\ell}\le s+3\ell\le2s+1\le s^2.
$$

Put $d=\min(a/2,1/(L+1))$. Then $2^{d\ell}\le s$ even when $\ell<L$, since there it is at most two. Using $9\le 2^4$ gives **one constant for the full range**, $(n/k)^{(d/4)k}\le s$. This avoids the [asymptotic subtraction][logs]. A separate [gate count](Gates.md) even removes the additive cost for the full parts used upstream. The new Lean proof allows the entire cost.

## A sharp check on the number of slots

Here is a further written check. Allow unequal part sizes $t_i$ and require only $\sum_i3^{t_i}\le n$. Let $t=\lfloor\log_3(n/k)\rfloor$, allowing zero. The maximum number of left vertices that fit is

$$
b=kt+\left\lfloor\frac{n-k3^t}{2\cdot3^t}\right\rfloor.
$$

Moving a vertex from a larger to a smaller part whenever their sizes differ by at least two strictly reduces cost. For a fixed total the cheapest sizes thus differ by at most one. Starting with $k$ parts of size $t$, each increase costs $2\cdot3^t$ and fewer than $k$ increases fit. This proves the formula.

The smallest constant $A$ working for all $n,k$ in $(n/k)^k\le A^b$ is **8**. At $(6,3)$ one vertex fits and the left side is eight. For the upper estimate write $r=b-kt$.

* If $t=0$, then $n\le k+2b+1$ and $k\le 2b+1$. Apply the arithmetic-geometric mean inequality to $k$ copies of $1+(2b+1)/k$ and $2b+1-k$ copies of one. Their mean is two, giving $(n/k)^k\le 2^{2b+1}\le8^b$.
* If $t=1$ and $r\ge k/3$, then $n/k<9$ and $9^k\le8^{4k/3}$. Otherwise $n/k<3(1+2(r+1)/k)\le8$ since $k\ge2$.
* If $t\ge2$, then $n/k<3^{t+1}\le8^t$.

[Integer checks](packing.py) independently maximize the number of vertices by dynamic programming at all 65,025 admissible pairs through $n=512$. The [log](packing.log) also records 4,200 tests of the torus endpoints. This constant describes the worst-case slot budget. It is not an optimal circuit exponent.

## Scope of verification

The [dependency trace](Uniform.log) checks 43 selected declarations at four roots. The original matching and clique proofs reach 19 and 31. The two new proofs reach 13 and 28. All four share ten, including the expander, the lower bound for the graph before splitting and the split construction. The new clique proof bypasses 14 selected upstream steps including numbering, log-space adjacency, the original choice of parts and the logarithmic estimate. It uses the original [upper bound][upper]. We made no independent proof of the underlying expander or the full lifting theorem here.

[The extractor](clique.py) reads 101 pinned module bodies, 47 from Note 153. We compared each with its Git object. We compiled the tactic attribute separately, bundled the other 100 bodies into one module with separate scopes and compiled the audit file against it. The [only build warning](Original.log) concerns inherited documentation on a stack-machine command. We allowed warnings in that section and checked the exact message. All 22 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

Run [the replay](replay.sh) with `sh replay.sh /path/to/crypto-notes`, Python 3.10 or later, Lean 4.34.1 and an absolute `LEAN_PATH` for the project's Mathlib dependencies. We ran the build and verification stages separately with normal imports after the cached checks. The warning, proof transcript and four Python logs matched. This does not retest all original module boundaries.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/intro.tex#L5-L16
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/consequences.tex#L4-L16
[separate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Hardness.lean#L13-L26
[number]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/LowerBound.lean#L21-L61
[expand]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Expander.lean#L47-L62
[blow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/BlowUp.lean#L71-L98
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/DegreeThree.lean#L25-L99
[fit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L66-L117
[embed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Hardness.lean#L35-L66
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Statements.lean#L17-L31
[parts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L62-L77
[matching]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/MatchingToClique.lean#L42-L111
[substitute]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L41-L60
[logs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L79-L125
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L128-L173
