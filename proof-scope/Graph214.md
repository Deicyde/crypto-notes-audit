# Note 214 · Where the graph count needs its exception

**The stated List 1-2-3 theorem survives this review.** The simpler permanent criterion alone misses a precisely identifiable class of graphs. The formal proof uses the correct stronger counting argument. Combining the two gives a further result.

> In each connected component with edges, one specified edge may have a list of just two values while the other edges have three. The only exception is the middle edge of a component that is a three-edge path. For that edge three values really can be necessary when initial vertex weights are allowed.

This holds for finite simple graphs without isolated edges over any characteristic-zero field. It allows arbitrary initial weights and unrelated sets of distinct values on the edges. The proof and the further result on prescribing a value below are deductions from the pinned source. They are not claimed as results of the authors.

## What actually composes

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/intro.tex#L9-L14) and [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L15-L21) agree on finiteness, simplicity, an initial weight at every vertex and a separate set of three real numbers for every edge. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/OneTwoThree.lean#L17-L39) works over any characteristic-zero field.

* Give each edge $uv$ an arbitrary orientation. Its row is the difference of the incidence rows at $u$ and $v$. Its own coefficient is zero. Its support consists exactly of the other edges meeting it, each with coefficient $1$ or $-1$. [The implementation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/EdgeForms.lean#L44-L77) handles either orientation, subtracts the initial weights in the correct order, and supplies dummy lists for nonedges. The [isolated-edge exclusion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L22-L28) makes every actual row nonzero. Isolated vertices are harmless. A component consisting of one edge is impossible at equal starting weights, although unequal starting weights already distinguish its endpoints.
* [Refined splitting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Refined.lean#L100-L128) derives a nonsingular minor and a bounded monomial from the weighted Hall inequalities. The [protected-row argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/ReadingOff.lean#L67-L98) uses the nonzero row multiplicity in the field. An empty row set is handled separately. [Ordinary splitting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Splitting.lean#L51-L71) gives complementary blocks after independent row and column reorderings. No principal-minor condition is assumed.
* [Corollary 4.2(a)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L43-L74) protects one row and gives the $2k-1$ threshold when each condition forbids one value. [Theorem 6.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Applications/Permanents.lean#L14-L22) applies this with column capacities one. [Corollary 4.2(b)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L84-L105) handles every one-variable row at once. If the determinant takes one, it must also take its unique variable. Nonsingularity gives distinct such variables. Their factors are restored in the polynomial. This is the branch used for the graph theorem.
* A [squarefree coefficient](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/PermanentAsCoefficient.lean#L42-L61) is the corresponding permanent. If a column $i$ is used $d_i$ times, its labelled copies give $\prod_i d_i!$ permutations for each selection of the same monomial. Thus the repeated-column permanent is the original coefficient **times** this factor. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/twice.tex#L11-L21) correctly allows for a factor. [Lemma 4.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Nullstellensatz.lean#L32-L60) keeps the top-degree coefficient when constants are subtracted and uses lists larger than the individual exponents. The lemma itself works over arbitrary fields. Its formal proof uses only the forbidden values actually given.

The matrix applications also keep the required quantifiers. [Two nonzero generalized diagonals](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Applications/Permanents.lean#L24-L58) give at least $2k$ supported columns in the concatenation, or at least $2k-1$ when the second block has a matching covering all but one row. Expanding a nonzero permanent of two copies and taking the larger group of rows gives [order at least $\lceil n/2\rceil$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Applications/Permanents.lean#L73-L95).

## Exactly when the first count fails

Write $N(J)$ for the union of the row supports of edges in $J$. If every variable is given two columns, the hypothesis of Theorem 6.1 reduces to $|N(J)|\ge|J|$, since $2|N(J)|$ is even. On the three-edge path the two outer rows both use only the middle variable. They see two columns, short of the three required. This does not imply a zero permanent. The two outer rows can use both copies of the middle column.

In fact the following formula holds for every finite simple graph, even with isolated edges. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/twice.tex#L62-L70) credits Anholcer and coauthors with the connected obstruction. Here is a direct proof of the exact deficiency.

$$
\max_{J\subseteq E}\bigl(|J|-|N(J)|\bigr)
=\#\{\text{tree components with a perfect matching}\}.
$$

Work in one connected component with edges. Write $A=J\cap N(J)$ and $B=J\setminus A$. The edges of $B$ form a matching, disjoint in vertices from $A$. If $B$ is empty the deficit is nonpositive. Otherwise contract the $|B|$ matching edges and identify all uncovered vertices to a single additional vertex if any exist. Delete loops. Every remaining edge lies in $N(J)\setminus J$, since it meets a matching edge and is outside $J$. The result is connected. If a vertex was uncovered, at least $|B|$ edges remain. A positive deficit therefore requires a perfect matching $B$, in which case $A$ is empty. Then $N(J)=E\setminus B$, and the deficit is $2|B|-|E|=|V|-|E|$. It is positive exactly for a tree and equals one there. Components contribute independently, and an isolated vertex contributes zero.

## Why one two-value list works

A **single-variable row** uses precisely one edge variable. Let $s_i$ be the number of such rows targeting variable $i$. The [graph count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/GraphCount.lean#L34-L69) gives one unit of demand to a single-variable row and two to any other row, with supply two per variable. In particular $s_i\le2$. An edge can have at most one such row at each endpoint, since the common endpoint must have degree two and the opposite end of the single-variable edge must be a leaf. Thus $s_i=2$ exactly at the middle of a three-edge path component.

Remove these rows and reserve $s_i$ copies of column $i$ for them. For any $k$ remaining rows, take their variable set $U$ and put back every removed row targeting a member of $U$. No new variable appears. The graph count gives

$$
2k+\sum_{i\in U}s_i\le2|U|.
$$

There are therefore at least $2k$ available columns, counted with multiplicities $2-s_i$. Shortening the specified edge's list to two removes one further column. If its $s_i$ is at most one, capacities stay nonnegative and any nonempty $k$ rows still see at least $2k-1$ columns. Theorem 6.1 supplies a nonzero permanent. If the chosen submatrix used $t_i$ copies of variable $i$, restore $s_i$ more and expand along the returning single-variable rows. Their $s_i$ labelled entries can use any distinct copies of $i$, including copies chosen before restoration. All remaining submatrices have the same permanent up to column order. Thus the multiplier is $\pm\prod_i (t_i+s_i)!/t_i!$, nonzero in characteristic zero. Equivalently, multiply the surviving monomial by the forced single-variable factors. Lemma 4.3 now gives the weighting. Apply the argument separately in each component.

For sharpness, take the path $v_0v_1v_2v_3$ with initial weights $(1,0,0,2)$ and middle list $\{1,2\}$. The left edge forbids middle weight 1 and the right edge forbids 2, regardless of their own weights. This obstruction uses the initial weights. It does not show that the same failure occurs when they are all zero.

## What if one edge weight is fixed in advance?

In a connected eligible component let $f$ have a prescribed value. Say that an edge has $d_e$ neighbors when its row contains $d_e$ variables. If $s_f>0$, a single-variable row can be made impossible by choosing its initial difference to match the prescribed value. Assume $s_f=0$ and move that value into the constants. Every row remains nonzero. The same test of reserving all single-variable rows and applying Theorem 6.1 to the others now succeeds **exactly when** one of these holds.

1. Some original row has just one variable.
2. Some neighbor of $f$ has $d_e=2$.

The necessity concerns this test. If neither holds there is no single-variable row after deletion. All $m$ rows see at most $2m-2$ columns, one too few.

For sufficiency write $b_e=\min(2,d_e)$. First classify equality in the graph count $\sum_{e\in J} b_e=2|N(J)|$ for nonempty $J$. Using $A,B$ above, give the edges in $A$ their own two endpoint tokens. Each edge of $B$ takes the token at its shared vertex from each neighboring edge. The tokens are disjoint. Equality requires every member of $A$ to have $d_e\ge2$, every member of $B$ to have $d_e\le2$, and both endpoints of every edge of $N(J)\setminus J$ to be covered by $B$. If $B$ is nonempty, its vertices can then have no edge leaving them. Connectedness forces $J=B$ to be a perfect matching. If $B$ is empty, $N(J)=J$ forces $J=E$, with no single-variable row.

Now remove column variable $f$, writing $N',b'$ for the new supports and demands. Only sets with $f\in N(J)$ lose supply, and they lose two. For an original equality set containing $f$ in its neighborhood, at least one row drops from demand two to one. In the perfect matching case each matching edge touching $f$ had precisely two neighbors because $s_f=0$. In the whole-graph case condition 2 must hold. Every other affected set already had at least one unit of slack. Thus

$$
\sum_{e\in J} b'_e\le 2|N'(J)|+1.
$$

Each remaining variable still has at most two single-variable rows targeting it. For rows other than $f$ the endpoint argument applies in the graph with $f$ deleted. If row $f$ itself targets a single variable, their shared endpoint now has degree one, leaving only the other endpoint for a second row. Reserve these columns. For any $k\ge1$ other rows, putting the corresponding single-variable rows back into the last inequality leaves at least $2k-1$ available columns, as required.

Failure of this test can coexist with a solution. Fix any edge of a four-leaf star. With the center first in each comparison, the homogeneous product in the other variables is $(x+y+z)(x+y)(x+z)(y+z)$. The coefficient of $x^2yz$ is 4, enough for arbitrary initial weights in characteristic zero.

## Field boundary and independent checks

[The source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Sharpness.lean#L113-L148) gives prime-characteristic obstructions to splitting, counting and nonzero permanents. For the graph conclusion itself, in characteristic $p\ge3$ put $\{0,1,2\}$ on every edge of $K_{p+1}$ with zero initial weights. All sums lie in the $p$-element prime subfield, while all $p+1$ sums must be different. In characteristic two with at least three field elements, use $\{0,1,a\}$ with $a\ne0,1$ on $K_5$. All sums lie in the four-element additive span of $1,a$. Over the two-element field there are no three-element lists.

[Exact checker](graph214.py) · [output](graph214.log). Run `python3 -B graph214.py` with Python 3.10 or later. The program partitions every labelled simple graph through six vertices into 209 isomorphism classes and checks the deficiency formula over 145,253 representative row sets. Among 1,111 distinguished-edge choices on eligible connected representatives, the two-value exception is precisely the one predicted. For 888 fixed-edge cases where the count is inconclusive and $s_f=0$, direct integer polynomial multiplication finds a bounded monomial avoiding $f$ in every case. For dense graphs the checker may zero further variables to find such a certificate. A surviving monomial then has the same coefficient in the original product. This finite observation leaves the general case beyond the fixed-value test open.

The source review traced the named Lean proofs and their hypotheses. The independent checks cover finite instances. No fresh build of the upstream Mathlib project is claimed.
