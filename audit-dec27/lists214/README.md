# Note 214 · When do signed lists change the answer?

**The graph theorem allows arbitrary initial weights and arbitrary triples of real numbers. The weak hypergraph corollary makes both restrictions explicit.** The [paper][paper] and [formal statements][formal] agree. This recheck finds no new specification error. It locates the first uniformities at which those restrictions matter.

For a finite hypergraph with distinct edges, each meeting another edge, write $r$ for the common edge size. A solution must make the vertex sums nonconstant on **each** edge. Start all vertex totals at zero, then add the weights of incident edges. A list contains three distinct real numbers. Each edge has its own list.

| Change from Corollary 6.6 | Always possible | Can fail |
| --- | --- | --- |
| Allow arbitrary initial weights, keeping positive lists | $r=2$ | Every $r≥3$ |
| Allow arbitrary lists, keeping zero initial weights | $r=2,3$ | Every $r≥4$ |

The examples and the proof for $r=3$ below are deductions in this audit. The [original argument][inner] handles every $r≥2$ with zero initial weights and positive lists. It handles all edges without a private vertex through the [counting criterion][counts]. A private vertex belongs to just one edge. When one exists, positivity gives a strict increase from that vertex to a vertex also lying in another edge. The switch to [integer labels 1, 2 and 3][natural] preserves both hypotheses.

At $r=2$ this is exactly a [simple graph without isolated edges][graph]. [Theorem 1.1][one] supplies even both changes together. The [hypergraph sum][sums] counts every incident edge once, so its value is the same as the graph sum in this case. The [proof of Theorem 1.1][proof] allows arbitrary initial differences. See also the [earlier graph review](../../proof-scope/Graph214.md).

## Obstructions

**Initial weights.** Take one three-vertex central edge. At each central vertex attach one more edge with two private vertices. Use $\{1,2,3\}$ everywhere and initial weights $-1,-2,-3$ on the central vertices, zero elsewhere. A central weight $i$ cancels the initial weight $-i$ at one junction. The attached edge there has equal sums at all its vertices, whatever its own weight.

**Signed lists.** Start with four central edges named $a,b,c,d$. Make nine junctions labelled by the following sets of central edges.

    a   b   c   d   ac   ad   bc   abd   bcd

Each central edge consists of the four junctions containing its name. At each junction attach an edge with three fresh private vertices. This gives 13 distinct edges on 36 vertices. Every edge has size four and meets another. All initial weights are zero. Give $a,b$ list $\{0,1,2\}$, give $c,d$ list $\{0,-1,-2\}$, and use any positive triple on each attached edge.

The sum at a junction minus the sum at a private vertex of its attached edge is exactly the total of the named central weights. Each of the nine totals must be nonzero. The four singleton junctions exclude zero. The pair junctions force $a=b$ and $c=d$ with $a≠-c$. If $a=1$ then $a+b+d=0$. If $a=2$ then $b+c+d=0$. Either way an attached edge fails.

Adding fresh private vertices to every edge to reach a larger common size preserves these obstructions, with zero initial weights on all new vertices. The equal sums on the failing attached edge remain equal. Neither example contradicts [Corollary 6.7][strong], which excludes twins such as two private vertices of the same edge.

### What if zero is excluded from every list?

Merely excluding zero still permits failure. Here is a 7-uniform example with zero initial weights. Use the seven triples

    123   145   167   246   257   347   356

as lists of positive magnitudes. Make seven row edges on a 7 × 7 grid, one per triple, and seven column edges with the corresponding negative lists. At each of the 49 grid vertices attach an edge with six private vertices and list $\{1,2,3\}$. All edges are distinct, of size seven, and meet another edge.

Color each of the seven magnitudes according to whether a row chose it. Every triple contains a chosen magnitude. Every two-coloring has a monochromatic triple, as [Fano.lean](Fano.lean) checks on the 128 possible colorings. Thus some triple has all three magnitudes chosen by rows. Its negative column weight cancels a row weight at their intersection, making the attached edge constant. This example establishes failure without zeros. It does not identify the first uniformity with that extra restriction.

## Why the zero-offset statement survives for every 3-uniform instance

The following is a written proof from Theorem 1.2 and the Combinatorial Nullstellensatz. In fact the same argument works over any characteristic-zero field. Here "positive coefficients" refers to positive integers embedded in the field.

### Separate a disjoint family

Form a graph on the hyperedges by joining two distinct ones that intersect. Write $N(X)$ for the union of the open neighborhoods of members of $X$. Choose $X$ maximizing $|X|-|N(X)|$, allowing the empty set. Then $I=X\setminus N(X)$ is independent and still maximizes the difference. Indeed $N(I)\subseteq N(X)\setminus X$, since a member of $I$ has no neighbor in $X$. Write $C=N(I)$. The hyperedges in $I$ are pairwise disjoint.

For any $T$ disjoint from $I$, maximality applied to $I\cup T$ gives

$$
|I|+|T|-|C|-|N(T)\setminus C|\le |I|-|C|.
$$

Hence Hall's theorem matches every edge outside $I$ to a distinct neighboring edge outside $C$. For each matched pair $e,f$, compare a vertex of $e\cap f$ with one of $e\setminus f$. Both exist by adjacency, equal sizes and distinctness. The [difference form][forms] contains the weight of $f$ with nonzero coefficient. After the weights on $C$ have been fixed, every $k$ such comparisons still involve at least $k$ free variables and therefore at least $2k$ spare values. [Theorem 1.2][counts] solves them simultaneously, with the already fixed contributions moved to the constants.

It remains to choose the weights on $C$ to satisfy the requirements on $I$. No later choice affects these requirements, since within each edge its own weight cancels from comparisons.

### A fact about positive coefficients

Consider nonempty sums with positive integer coefficients, each required to be nonzero. Each variable occurs in at most three rows and has three possible values. We may give **one** row an arbitrary forbidden value instead of zero. Then all requirements can be met.

Merge duplicate single-variable restrictions, normalizing the coefficient first. A variable $i$ has $s_i≤1$ such restrictions, except possibly one variable with $s_i=2$. Reserve $s_i$ places for these rows out of its two spare values. For any $k$ remaining rows, let $d_i$ count their uses of $i$ and $U$ be the variables they use. Each row uses at least two variables. Since $d_i+s_i≤3$, we get

$$
2k\le\sum_{i\in U} d_i\le 2\sum_{i\in U}(2-s_i)+1.
$$

By integrality, at least $k$ places remain in $U$. Hall's theorem assigns each row to a variable it uses, at most twice per variable including the reservations. In the product of the homogeneous forms this choice contributes to a monomial of exponent at most two in each variable. All contributions to its coefficient are positive integers, so it survives. [Lemma 4.3][null] proves the claim with the prescribed forbidden values.

### A minimal obstruction would use every incidence

Use the weights on $C$ as variables. For $e\in I$, write the three vertex sums after subtracting the common weight of $e$. Call these three partial sums its groups. Each is the sum of variables whose edges meet $e$ at that vertex. At least one group is nonempty.

* If any group is empty, impose the single stronger condition that the sum of all three partial sums be nonzero. This is a positive-coefficient row. An empty group has value zero, so success suffices.
* Otherwise use the exact requirement that the three partial sums are not all equal. Call this an inner row.

Suppose an inclusion-minimal unsatisfiable subfamily exists. Its bipartite graph of rows and the variables they use is connected, since disjoint components can be solved independently. Every used variable appears in at least three rows. Otherwise solve all rows missing it by minimality, then set the variable. A positive row bans at most one choice. An inner row also bans at most one, because an edge of $C$ meets the row's edge in a nonempty proper subset. Comparing a vertex in the intersection with a vertex outside it determines at most one forbidden value.

Each variable comes from a three-vertex edge and the row edges are disjoint. It therefore occurs in **exactly three** rows of this subfamily and at exactly one vertex of each. In particular, the groups of every inner row are now disjoint nonempty sets of variables. At least one inner row is present by the positive-coefficient fact.

### The three groups must be separated

Delete any inner row $e$ from the incidence graph. No remaining component can contain variables from two different groups of $e$. If it did, name those groups A and B. Replace the requirement at $e$ by the inequality of the sums of A and the third group, omitting B. This strengthens a single row, so the new family is still unsatisfiable. Take a minimal unsatisfiable subfamily again. It must contain the changed row, as every proper subset of the original family was satisfiable.

The three-occurrence argument still works, since the new row also bans at most one value per variable it uses. Thus each used variable still has all three of its original incidences. Starting in A, follow the path to B avoiding $e$. Each used variable forces inclusion of all its incident rows. Every unchanged included row uses all its original variables. The variable reached in B would have to occur three times, although its occurrence at $e$ has just been removed. This is impossible.

### Finish at a branch with only positive rows

Among all components obtained by deleting one inner row, choose one of least size, say $D$ after deleting $e$. It contains no other inner row. Indeed, if it contained $f$, deleting $f$ from the original connected graph would leave at least three components by the separation just proved. Only one contains $e$. Each other component lies strictly inside $D$, since every node outside $D$ has a path to $e$ avoiding $f$.

Choose an assignment satisfying every row except $e$, using minimality. The variables of $D$ occurring at $e$ form a nonempty subset of just one group. Freeze everything outside $D$. Require the sum of this subset to avoid the unique value that would make its entire group equal to a second, fixed group. This adds one positive-coefficient row with an arbitrary forbidden value. Each variable still occurs at most three times, since the new row uses only variables that just lost their incidence at $e$. All other rows of $D$ are positive. The positive-coefficient fact now gives a solution, contradicting the choice of the obstruction.

## Reproduction and limits

Run from the audit checkout with Lean 4.34.1.

```sh
sh audit-dec27/lists214/replay.sh
```

[Pendants.lean](Pendants.lean) checks the explicit edge sets including distinctness as sets, uniformity and adjacency, and proves failure directly using sums of incident edge weights. Only the central weights are restricted. Integer equalities carry over to the real lists by the standard embedding. [Incidence.lean](Incidence.lean) checks the deficiency arithmetic, the three-choice step, the capacitated Hall count, propagation along a path given saturation and the least-branch argument given separation. The latter minimizes over nonempty unions of components, which yields the same minimum as taking individual components. [The runner](replay.sh) compares [15 axiom reports](expected.log). These are standalone Std checks. The seven-triple collision is verified in [Fano.lean](Fano.lean). The general decomposition, minimal-obstruction proof, polynomial argument and interpretation of the source are written mathematics. This replay does not rebuild the upstream Mathlib project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/uses.tex#L75-L87
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L180-L186
[inner]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Applications/Hypergraphs.lean#L58-L90
[natural]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Applications/Hypergraphs.lean#L91-L99
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L20-L28
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L15-L21
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/OneTwoThree.lean#L17-L39
[sums]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L30-L33
[strong]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L195-L202
[counts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L40-L47
[forms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Applications/Hypergraphs.lean#L17-L27
[null]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Nullstellensatz.lean#L32-L53
