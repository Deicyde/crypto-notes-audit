# Note 214 · Does the graph theorem rely on the saving for one-variable rows?

**Theorem 1.1 survives even if that step is removed.** We checked the full [graph claim][paper] with arbitrary initial weights and three distinct real choices on each edge, as in [Lean][statement]. On the connected graphs where the simpler count fails, there is a direct weighting argument with no matrix theorem at all. It gives a sharp minimum across the class.

A tree with a perfect matching of size $p\ge2$ has at least

$$
3\cdot 2^{p-1}\left\lfloor 2^p/3\right\rfloor
$$

valid weightings. An ordinary path attains this bound for every $p$. This count is our check on the reduction. The source only claims existence.

## Where the proof needs attention

The [formal proof][use] invokes the saving in [Lemma 2.1][count] for every edge with just one neighbor. Without the saving, a set $J$ of rows needs at least $|J|$ neighboring edges. By the [earlier deficiency proof](../../proof-scope/Graph214.md), this fails in a connected component exactly for a tree with a perfect matching. In all other eligible components the [ordinary doubling argument][double] applies. Isolated vertices need no choices.

We can also locate **all** nonempty proper sets attaining equality in Lemma 2.1 within a connected component. They are perfect matchings whose contraction gives a path or a cycle, allowing a cycle of two parallel edges. In the [token proof][tokens], equality leaves no unused token and gives no row more than its demand. Thus both ends of every external neighboring edge must touch edges of $J$ isolated within $J$. Any adjacent pair within $J$ would belong to a part with no edge leaving it, contrary to connectivity and properness. Hence $J$ is a matching covering every vertex. Each matching edge sees at most two external edges, since it takes a token from each. Contracting gives the stated classification, and conversely the degrees in such a contraction sum to twice the number of external edges as required.

## Direct choices on the exceptional components

Contract the matching $M$ to obtain a tree $H$ on $p$ vertices. Call the remaining edges $F$. First choose weights on $F$ to satisfy the comparisons across $M$. By the [incidence formula][incidence], each matched pair gives one forbidden signed sum of the $F$ weights incident at the corresponding vertex of $H$. Its own weight cancels. Work from leaves inward. On deleting a leaf, choose its last edge to meet its comparison and absorb the chosen contribution at the other end. The last edge must satisfy two comparisons and has three choices.

Now give the root pair any matching weight, then work down $H$. Each next matching weight must avoid only one value to satisfy the comparison across its parent edge in $F$. This gives at least $3\cdot 2^{p-1}$ completions, preserving every earlier comparison. When $H$ is a cycle instead, each of the two stages is a cycle of pairwise constraints. Choose around the cycle, with at most two values excluded at the last step. This also works with two parallel constraints.

## Why at least $\lfloor 2^p/3\rfloor$ first-stage choices survive

Call three nonnegative integer counts **balanced** if they differ by at most one. We use a fact about finite multisets of reals of size $T$. Suppose each single value occurs at most $\lceil T/3\rceil$ times and each pair of distinct values occurs at most $\lceil 2T/3\rceil$ times in total. These bounds persist when adding independent multisets, counting every pair of choices with multiplicity.

To see this, fix one or two target sums and hold the second multiset fixed. Score each first value by the number of second choices hitting a target. Moving all the first mass to the three highest scoring distinct values with balanced counts, largest first, can only increase the score. Indeed, the first one, two and three cumulative masses then reach their upper bounds. Pad with zero scores if needed. Repeat for the second multiset after the first replacement.

For three distinct values on each side with balanced masses totaling $T,U$, one target selects a partial matching in a three-by-three array. Two targets leave a perfect matching in their complement. Every row and column has an unused cell. Two rows cannot have just one unused column between them, since a two-by-two array of sums contains at least three distinct values. These are Hall's conditions. The maximum and minimum weights of a perfect matching are $\lceil TU/3\rceil$ and $\lfloor TU/3\rfloor$ by pairing the balanced counts in the same and opposite orders, respectively. This proves both bounds.

Root $H$ at a leaf. For each nonroot subtree of size $s$, retain $2^s$ valid assignments including its parent edge, balanced over that edge's three choices. At a leaf retain any two valid choices. At an internal vertex the retained child assignments give $T=2^{s-1}$ combinations. Their signed sum obeys both bounds above, since changing signs preserves them. Each parent choice excludes a different sum. For $T=3q+1$ each choice allows at least $2q$ combinations and at most one allows only $2q$, by the two-value bound. For $T=3q+2$ each allows at least $2q+1$ and one allows at least $2q+2$, since at least $2T$ choices survive in total. In either case retain balanced counts totaling $2T$. The root removes at most $\lceil 2^{p-1}/3\rceil$ of the retained assignments, proving the claim.

## Attainment and checks

On the path with $2p$ vertices take all lists $\{0,1,2\}$ and all initial weights zero except the last, which is one for even $p$ and zero for odd $p$. The $p-1$ even-position weights must differ consecutively and avoid the two endpoint offsets at their respective ends. Including the offsets gives a length-$p$ walk on the triangle with fixed ends. The adjacency matrix is the all-ones matrix minus the identity, with eigenvalues $2,-1,-1$. Its $p$th power has diagonal $(2^p+2(-1)^p)/3$ and off-diagonal $(2^p-(-1)^p)/3$. Our offsets select the smaller entry. The odd-position weights need only differ consecutively, giving exactly the claimed number of completions.

[Python](weights.py) checks 141,215 row sets on all 141 connected graph representatives of orders three through six, 247 two-target patterns, and 4,096 pairs of masses. It tests three list and offset choices for every labelled contracted tree with two to four vertices and every assignment of external edge ends to the matched pairs. It also [enumerates every weighting of the sharp paths through 14 vertices](weights.log). The universal argument is written. This check does not independently prove ordinary splitting for the remaining components.

~~~sh
python3 -I -B weights.py | diff -u weights.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/intro.tex#L9-L16
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L15-L21
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/OneTwoThree.lean#L17-L39
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/twice.tex#L62-L74
[double]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/twice.tex#L11-L21
[tokens]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/GraphCount.lean#L34-L69
[incidence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/EdgeForms.lean#L27-L52
