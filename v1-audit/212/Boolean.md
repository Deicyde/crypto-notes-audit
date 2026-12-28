# Note 212 · Does the Boolean bound rely on unattainable minima?

**No. We checked the original proof of Theorem 1.3 in Lean and proved the same statement by finite descent.** The second proof works with one current tuple of matrices at a time. It never takes the infimum over tuples. We also removed the original method of adding a variable, which can run out of choices over the binary field.

The [paper][paper] and [Lean][goal] bound the dimension left in every degree after imposing $m$ homogeneous equations of degree $d$ in $n$ variables whose squares are zero. The field has characteristic two, $d\ge1$ and $dm\ge n$. Lean also permits $n=0$. The prediction is

$$
K=(1+z)^n/(1+z^d)^m,
$$

cut off at the first nonpositive coefficient. The [formal conclusion][end] includes finite fields. Its intermediate proof over an infinite field uses the algebraic closure of the given field.

## Two places where a proposed counterexample could matter

* **Too few field elements.** At $n=2k$, the [ordered interpolation test](Fields.md) on $k$ disjoint quadrics needs at least $k+2$ field elements. In particular, even four elements can fail at $k=3$, when the degree-two prediction is positive. Both sources extend the field before using interpolation. Independently, [Sections.lean](Sections.lean) proves that replacing each $x_i$ by $x_i+t$ works over the original field. Setting any one of the $n+1$ variables to zero gives exactly the original quotient dimensions, for arbitrary matrix size. In Lean the added variable is first and subtraction equals addition.
* **No spare evaluation point.** When $dm=n$, the [count in Proposition 7.2][count] has zero extra points in degree one. [Reversing the paper's map](Count.md) proves that the count is exact for the constructed expansion. The corresponding inequality between infima can still be strict. One example leaves eight dimensions in degree three while a different legal output leaves none. This is after the cutoff. The proof requires only the upper bound.

## A second comparison proof

The [paper][pair] optimizes each degree over all square-zero tuples. The [original Lean proof][best] finds a tuple close to all the relevant optima simultaneously. Attainment of the optima by a single tuple would be a stronger demand.

Here is how to avoid those optima altogether. Write $P$ for the quotient dimensions of the current tuple divided by its matrix size. Put $c=dm(n+1)$ and let $T$ mean [adding and then removing one variable and one matrix][round]. The [prediction satisfies][fix] $TK=cK$. The construction followed by [mixing with the starting tuple](Apply.lean) gives a new tuple with series $Q$ satisfying

$$
Q\le P,\qquad cQ\le TP.
$$

All inequalities are coefficientwise. This step still uses [mixing over an infinite field][mix].

Suppose $P_e/K_e=r<1$ before the cutoff. The following estimates are proved in [Finite.lean](Finite.lean).

1. If a move changes each coefficient through $e$ by at most $\delta$, then $P_i\le(r+M_e\delta)K_i$ for every $i\le e$. Here $M_e\ge0$ depends only on $T,c,K,e$.
2. Set $\delta=(1-r)/(M_e+1)$. Since $P_0=K_0=1$, the estimate is impossible. Every move must therefore decrease the sum of the first $e+1$ coefficients by more than $\delta$. The same argument applies after each move because the ratio in degree $e$ cannot increase.
3. A nonnegative sum cannot decrease by that much indefinitely. This excludes the proposed deficit in finitely many moves.

For the first estimate, start at $M_0=0$. In the induction from $j$ to $j+1$, let $q=P_j/K_j+M_j\delta$, $w=(Tz^{j+1})_j$ and $L=c(M_j K_j+1)/w$. The [averaging property][weights] gives $w>0$. By induction $P_i\le qK_i$ through degree $j$. If $P_{j+1}<qK_{j+1}-L\delta$, applying $T$ and comparing with $qK-L\delta z^{j+1}$ would give

$$
(TP)_j<c(P_j-\delta)\le c Q_j,
$$

a contradiction. Thus $M_{j+1}=L/K_{j+1}$ suffices. This only divides by coefficients before the cutoff.

## An independent check on small quadratic cases

The [paper's counterexample][one] leaves just **one** dimension where the prediction is **65**. It uses one quadric in twelve variables, outside the theorem. Appending five zero quadrics preserves the quotient but changes the prediction to $1,12,60,148,120,-276,\ldots$. The cutoff moves from degree eleven to degree five.

In fact **every** allowed quadratic system through fifteen variables satisfies the bound by a short dimension count. Write $A=\binom n2$. For $m\ge A$ the prediction stops by degree two. Otherwise keep $s\le m$ independent generators spanning the original quadrics. Counting their multiples suffices through degree three. In degree four there are $sA$ products with a basis of the quadrics. Start that basis with the generators. The $s$ squares vanish and each unordered pair of different generators gives two identical products. These account for $s(s+1)/2$ independent relations because their positions are disjoint. Hence at least

$$
\binom n4-sA+\binom{s+1}2\ \ge\ \binom n4-mA+\binom{m+1}2
$$

dimensions remain. The right side is $K_4$. For the 497 pairs with $1\le n\le15$ and $\lceil n/2\rceil\le m<A$, the cutoff always occurs by degree five. At $n=16$ the cases $m=8,9$ need more than this count. The [integer check](cutoff.py) also recomputes the full twelve-variable example by binary elimination. See [output](cutoff.log).

## Verification

The [collector](collect.py) groups the bodies of 31 pinned Lean files, replacing their imports. The [original](Original.log) and [revised](Revised.log) transcripts print the same theorem statement. The [trace](Trace.lean) follows selected declarations in the Froberg namespace and reports the axioms of 40 and 48 declarations respectively. A [third build](Isolated.log) omits the original comparison and variable construction. It [checks that nine declarations are absent](Isolated.lean) and still proves the theorem using only the standard three axioms.

The second route shares the matrix expansion, variable removal, field extension and operator identities with the first. The interpolation threshold, exact dimension identity and small-case count are written arguments with separate integer tests. The replay covers Theorem 1.3 and its dependencies, without rebuilding the rest of Note 212.

Use Python 3.10+, Lean 4.34.1 and an absolute LEAN_PATH for the [pinned Mathlib][lake] and dependencies. The [replay](replay.sh) checks the three Lean transcripts and the two matrix tests. Run the small-case calculation separately.

~~~sh
sh replay.sh /path/to/crypto-notes
python3 -I -B cutoff.py | diff -u cutoff.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L54-L59
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Statements.lean#L30-L35
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo.lean#L98-L105
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/boolean.tex#L106-L118
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/boolean.tex#L7-L37
[best]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Elementary/Comparison.lean#L54-L98
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo.lean#L54-L84
[fix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/Operators.lean#L117-L120
[mix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/SquareZeroTuples.lean#L72-L79
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/Operators.lean#L59-L77
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/boolean.tex#L122-L134
[lake]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L5-L13
