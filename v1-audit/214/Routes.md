# Note 214 · Can one route pass the crossing test for all flats?

**Even the triangle requires more than one.** On the actual graph inputs $K_{2t+1}$, $t\ge2$, the [paper's one-exchange starts][order] need exactly $t(2t+1)$ routes to pass the crossing test for all positive flats. Allowing an arbitrary starting basis reduces this to exactly $t+1$. [Theorem 4.1][refinement] survives because the proof compares different routes before protecting the designated row.

## What is counted

Write $B_0$ for the variable basis, and $w$ for the final exponents, positive $b_j$ on rows and negative or zero $-c_i$ on variables. A flat contains exactly the labelled forms in its span. For a flat $X$, put $u(X)=\sum_{e\in X}u_e$. A route passes the test for $X$ if its unit steps never take $u(X)$ from zero to one. This suffices to avoid the corresponding denominator. We count routes needed to pass that test for each flat at least once. Individual steps might allow further cancellation. The counts give no lower bound on the number of terms in an algebraic identity.

For any starting basis $B$, put $u=1_B-1_{B_0}$. Then $f^u/f_B=1/f_{B_0}$. In the examples the labelled linear factors are pairwise nonproportional, so unique factorization forces these initial exponents for that fraction. If $w(X)>0$, a successful route **must** start with $u(X)>0$, even allowing arbitrary detours. Otherwise there is a first crossing. Conversely, performing all increases before all decreases works for every flat with positive starting sum. One extra route from $B_0$ with decreases first handles all nonpositive targets.

## The graph inputs

The [graph proof][weights] invokes [the singleton criterion][criterion] with demand two per row, since every edge in these complete graphs has at least two adjacent edges. Each column has capacity two, including the unused [nonedge columns][columns]. Each edge row is a difference of two vertex sums. The unoriented incidence rows of a complete graph on at least three vertices are independent in characteristic zero. Indeed, coefficients summing to zero across every pair must all vanish by a triangle. Consequently the edge forms have rank $2t$ and no two are proportional. None is proportional to a coordinate.

Each of the $t(2t+1)$ edge rows by itself is therefore a positive flat. Its route must start with that row in the basis. A single exchange covers at most one such singleton. An arbitrary basis covers at most $2t$, requiring at least $t+1$ routes.

For matching upper bounds, label the vertices by infinity and residues modulo $2t$. Take the $t$ cycles starting at infinity and visiting, in pairs,

$$
(j+k,j-k-1),\qquad k=0,\ldots,t-1,\quad j=0,\ldots,t-1,
$$

then returning to infinity. For each fixed $j$ the residues occur once each. The residue edges have endpoint sums $2j-1$ and $2j$ modulo $2t$, respectively accounting for all $t$ and $t-1$ unequal unordered pairs with those sums. At infinity the endpoints are $j$ and $j+t$. Thus the cycles partition the edges.

* For single exchanges, pair every row with the column of the next edge on its cycle. The entry is nonzero. Summing starting heights on $X$ over these exchanges counts its rows minus its edge columns, at least $w(X)/2$. Every positive flat gets a positive start.
* For general bases, take out the first edge of every cycle. The parts are $t$ paths of length $2t$ and a star of size $t$. For each part replace all its coordinate forms by its edge rows. The matching principal minor for a path is tridiagonal with zero diagonal and adjacent entries of magnitude one. The only contributing permutation pairs consecutive edges starting at the first, so the determinant has magnitude one. For the star, orient all edges away from the center to obtain the all-ones matrix minus the identity, with determinant $(-1)^{t-1}(t-1)$. All starts are valid and their heights sum as before.

The [triangle][triangle] has minima three and two, respectively, even when **all** flats must be covered. Number the rows as printed. Replace coordinates 1 and 2 by rows 1 and 2 together, or do them separately for the single-exchange version. Start these routes with increases. Replace coordinate 3 by row 3 on the last route and do decreases first. A positive flat with a single row contains no coordinates. With at least two rows it contains all three by dependence, and adding even one edge coordinate would force in all three edge coordinates and destroy positivity. Thus no positive flat contains a removed coordinate. Row 3 stays positive on its own route. Decreases first protect every nonpositive target.

## One protected row can force arbitrarily many routes

Take just $f=x_1+\cdots+x_n$, $b=n$, all $c_i=1$, $n\ge2$. Hall holds with equality. The positive flats consist of $f$ and any set of at most $n-2$ variables. For the flat omitting exactly $i,j$, a successful starting basis must include $f$ and omit $i$ or $j$. The chosen omissions must meet every pair, requiring at least $n-1$ routes. In particular no family that keeps the protected row out of every starting basis works.

Exactly $n-1$ routes suffice for all flats. Use every omission except $n$. From omissions $2,\ldots,n-1$ perform increases first. The only positive flat still needing coverage omits 1 and $n$. From omission 1, lower coordinate $n$ first, then each other remaining coordinate in turn, raising $f$ once immediately after each decrease. The whole set alternates between zero and minus one. The last positive flat starts at one, misses the first decrease, then stays positive. Variable-only flats never rise. In the final protected split the minor is empty, and the coefficient of $x_1\cdots x_n$ in $f^n$ is $n!$.

## Why the proof works

There is a real difference between the [Hall argument in Lean][hall] and the paper. Lean permits exchanging into a zero-capacity column. For $f=x+y$, $b=1$ and $c=(1,0)$, the positive flat consisting of $f$ permits swapping out $y$. Its exponent starts at $-1$ and must rise to zero. [Lean first goes to the coordinatewise maximum][route] of the start and target, so that extra increase is legal and the flat stays positive. The paper can always choose a positive-capacity column since the external neighbors carry total capacity at least $b(J_X)-c(I_X)>0$.

Conversely, if Hall fails at $J$, take the flat spanned by its neighboring coordinates. It contains every row in $J$, has positive target sum and admits no exchange outside. Thus even testing exchange only on flats detects all Hall violations in this arrangement.

The [comparison step][compare] calls the route lemma again for each offending prime. The [protection argument][protect] applies to a surviving final fraction, using that the specified row has nonzero weight and lies outside the original variable basis. It never demands protection during travel. The [final theorem call][apply] supplies exactly these premises.

## Replay and limits

The Lean file checks the projected crossing and counting arguments, including the graph lower bound and alternating schedule. The linear algebra, interpretation in the source and general cycle construction are written arguments. Python enumerates flats and bases by exact integer elimination on the triangle and one-row examples. It tests the graph minors through order 51 and checks Hall against exchange on 5,292 small inputs. This does not rebuild the source's differential identity.

~~~sh
python3 -I -B routes.py | diff -u routes.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Route.lean | diff -u Route.log -
~~~

[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/proof.tex#L89-L109
[refinement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/forms.tex#L13-L21
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/OneTwoThree.lean#L17-L39
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L84-L95
[columns]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/EdgeForms.lean#L24-L31
[triangle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/twice.tex#L5-L17
[hall]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Refined.lean#L39-L53
[route]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/Routes.lean#L48-L74
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/AllRoutes.lean#L43-L75
[protect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/ReadingOff.lean#L75-L98
[apply]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Refined.lean#L100-L128
