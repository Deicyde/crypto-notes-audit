# Note 153 · Does the clique reduction need extra gates?

**No.** In the [paper's model][paper] every input gate counts. The [published reduction][reduction] budgets up to $\Delta\ell$ extra gates for a bipartite graph with $\ell$ vertices per side. We proved that for the actual part sizes one can eliminate that entire cost. We also recovered the paper's finite upper bound including the output gate. Both sides of [Corollary 5.1][statement] survive.

## Reuse gates forced to zero

First, every unordered pair of distinct clique vertices needs an input gate in **every** correct circuit. Take a set of $k$ vertices containing the pair. The graph consisting of that clique and isolated vertices accepts. Deleting the chosen pair makes it reject. Thus its input must influence the output. Since $2\le k\le n/2$, there is more than one essential variable and the output cannot itself be an input. The [formal graph promise][model] also allows diagonal inputs, but every diagonal is false on every simple graph.

Write $m$ for the number of nonempty parts of size $t$, $j$ for the number of empty parts and $k=m+j$, $\ell=mt$. Assume $t\ge1$, integer $\Delta\ge2$ and $m\Delta^t+j\le n$. These conditions include the [formal choice][packing] at degree three. Reserve $\Delta^t$ clique vertices per nonempty part, including unused slots, and one per empty part. The [piece count][pieces] permits this. Let $Z$ count unordered pairs of distinct vertices that can never be compatible, including pairs incident to unused vertices. Then **$Z\ge |\Gamma|$**, where $|\Gamma|$ counts host edges.

* For $t\ge2$, all $m\binom{\Delta^t}{2}$ pairs within the reserved blocks are false. Each block contributes at least $\Delta^t\ge\Delta t$ since $2^{t-1}\ge t$.
* For $t=1$, same-block pairs contribute at least $m=\ell$. Each host edge is now a piece. Different edges ending at the same right vertex belong to different parts and cannot be compatible. This adds at least $\sum_w\binom{\deg(w)}{2}\ge |\Gamma|-\ell$ distinct pairs. This second count matters already for a complete two-by-two host with $\Delta=2$, where $Z=4$ but only two pairs are in the same block.

The [formal substitution][substitute] keeps every old gate and adds one new input per host edge. Each old input becomes the AND of its required edges or a zero. Two empty parts can give an empty AND, which correctly equals one. In contrast, an incompatible pair must give zero even if it has no required edges.

We can delete the input gates for all incompatible pairs. An AND directly fed by a deleted gate becomes an empty OR. An OR drops the deleted children. Keep every other internal gate, so even shared children and duplicate input gates cause no problem. Put the $|\Gamma|$ new inputs first and retain the other gates in their old order. Induction in that order gives the [same substituted function][matching]. Both constants are available as [gates of fan-in zero][model]. Thus

$$
|C'|\le |C|-Z+|\Gamma|\le |C|.
$$

In the paper's separate large-$k$ case, turning vertices into universal neighbors only needs to change incident inputs to empty AND gates. The remaining graph needs a clique of size $k'$ because at most $k-k'$ chosen vertices can be universal additions, and conversely all those vertices can be added. This costs no new gates either. Consequently the [matching lower bound][lower] transfers without subtracting any linear error for gates.

## The output gate in the upper bound

The [generic DNF construction][dnf] allocates a gate for every variable, one for every term and one for the output. Lean takes all unordered pairs including loops. Its actual count is

$$
\binom{n}{2}+n+\binom{n}{k}+1\le n^2+\binom{n}{k}
$$

throughout the stated range, since $n\ge4$. The [formal inequality][upper] with an extra one has slack. The output gate fits in the paper's budget.

In fact the upper exponent can be **2** in place of Lean's 5. For $k\ge3$, the count above sums the binomial coefficients at distinct levels $0,1,2,k$. At $n=2k$ it is at most $2^{2k}$. Increasing $n$ by one multiplies each summand by at most

$$
\frac{n+1}{n+1-k}\le1+\frac{2k}{n}\le(1+1/n)^{2k}.
$$

It follows by induction that the count is at most $(n/k)^{2k}$. For $k=2$ the full count is $n^2+1$. At $n=4$ this is 17, one above the stronger target of 16. At $n=5$ the bound holds and the same ratio proof applies thereafter. Simply omitting diagonal inputs works even at four vertices, giving 13 gates. One can also compute 2-clique by an OR of all six edges with seven gates in total.

The constant 2 is optimal for this DNF approach. Each graph consisting of a single $k$-clique and isolated vertices is a minimal accepting input. A satisfied monotone term must require exactly its edges. Thus at $n=2k$ one needs at least $\binom{2k}{k}\ge 4^k/(2k+1)$ terms. This last argument gives no such lower bound for general circuits.

## Reproduction

Run `python3 -I -B gates.py | diff -u gates.log -`. The [checker](gates.py) compares the unpruned and pruned circuits with direct enumeration of perfect matchings. It uses both the ordinary DNF and a version containing every diagonal input, a repeated variable and both constants. It checks all 512 three-by-three hosts and their 19,683 host/subgraph pairs. On the 18-vertex example, the original 307 gates become 319 with the formal substitution and 175 after pruning, with identical answers on all 4,096 subgraphs. The [log](gates.log) also covers empty parts and 39,601 numerical cases. The general arguments above are written proofs.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/intro.tex#L5-L10
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/consequences.tex#L7-L16
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Statements.lean#L62-L68
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L18-L59
[packing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L41-L77
[pieces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/MatchingToClique.lean#L27-L52
[substitute]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Circuits/Building.lean#L70-L103
[matching]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/MatchingToClique.lean#L78-L111
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L107-L124
[dnf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Circuits/Building.lean#L56-L68
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Consequences/Clique.lean#L128-L173
