# Note 194 · Which relations force the obstruction?

**Two primes suffice to recover the obstruction. Even for two fillings of the same loop in the same presentation, the prime detecting the obstruction can change.** This gives an independent route to [Theorem 1.3][obstruction] and the dimension and relation lower bounds in [Theorems 1.1 and 1.2][main]. The published proof survives the check.

The issue is local. In a derivation of a power of a word, two occurrences of a relator can cancel in the signed counts. Can a derivation of the torsion needed by the proof then use only independent relators? We tested exactly the cells that occur in a derivation, including any with total coefficient zero. The answer is no.

## Two primes on the actual support

Suppose a connected two-dimensional CW complex $D$ has $H_2(D;\mathbb F_p)=0$ for $p=2,3$. Then **every homomorphism $\pi_1 D\to G$ kills every finite-order element**. In particular, take a word $w$ representing a nonidentity element of $G$ in any presentation of $G$. In any derivation of $w^k=1$ for $k>0$, the exponent rows of the distinct relator cells used must be dependent modulo two or three. Apply the claim to the presentation complex using only those cells and the generators used. It still maps to $G$ on fundamental groups and $w$ still has finite order there. Its cellular boundary in degree two is the exponent matrix up to transpose.

Here is a proof independent of [the perfect subgroup conclusion][tower] and [the formal termination argument][formal]. Suppose the image of a torsion element is nontrivial.

1. **Pass to a finite witness.** Keep a finite connected subcomplex containing a loop and a null-homotopy of a positive power. These exist by compactness for CW complexes. Restrict the homomorphism along inclusion. The element remains torsion and its image stays nontrivial. The two homology vanishings pass to subcomplexes by injectivity of the boundary on two-chains.
2. **Remove the height.** Compose with [the height $G\to\mathbb Z$][line]. If the result is nonzero, pass to the connected cover for its kernel. Both the loop and the disc lift, since the loop has finite order. Keep a finite witness again. At either prime an infinite cyclic cover preserves injectivity of the boundary. Indeed its matrix over $\mathbb F_p[s,s^{-1}]$ specializes at $s=1$ to the downstairs matrix with full column rank, so some maximal column minor is nonzero over this domain. This is [the paper’s cover calculation][inherit] separately at each prime. If the height was already zero, skip this cover.
3. **Detect the torsion.** The finitely generated image now lies in a finite segment of [the line of groups][line]. The [segment quotient constructed earlier](README.md) is finite solvable with free kernel. Its order has no prime divisors other than two and three. Indeed the vertex orders are 6 and 24 and each enlargement uses a direct power of a subgroup of the next vertex, followed by an extension. A nontrivial torsion element survives since a free group has no torsion. Replace the finite quotient by the image of the current fundamental group, say $S$.
4. **Strictly shrink $S$.** Choose a quotient $S\to\mathbb Z/p$ of prime order, possible by solvability. Here $p$ is two or three. The composite character on the current complex lifts to an integer character. In fact the universal coefficient theorem and vanishing of $H_2(-;\mathbb F_p)$ give no $p$-torsion in the finitely generated integral $H_1$. The character therefore vanishes on its finite part and lifts on a free basis. Pass to the infinite cyclic cover for the kernel of this integer character. The loop and disc again lift. On a finite witness upstairs both vanishings persist, but the finite image lies in the proper kernel of $S\to\mathbb Z/p$ and the chosen element still has nontrivial image. Repeating contradicts strict decrease of the positive integer $|S|$.

Taking a finite cover directly at step 4 would lack the argument preserving the other prime. The integer lift is essential to this proof.

An almost acyclic two-complex passes both tests by [Lemma 5.2][inherit]. An isomorphism to $G$ would have to retain [the involution $a$][vertices]. This recovers the contradiction in [Lean][final], including for infinite complexes. A two-dimensional model of the paper's $X$ would have the homology of a circle. A presentation with $n$ generators and fewer than $n$ relators would have the same homology since $G$ has abelianization $\mathbb Z$. Thus both are excluded, just as in [the paper][conclusions]. This checks the obstruction, leaving the construction of $X$ and the module calculation as separate inputs.

## Exact fillings in the two presentations

Use [the four common relators][rows] $r_1,\ldots,r_4$, adding either $r_5=a^2$ as in the paper or $r_6=u^3$. Both give the same normal subgroup $R$. The [braid identities][braid] imply each additional relation from the other. The words $a,u$ have orders two and three in $G$. Count one face for each conjugate of a defining relator or its inverse, with multiplicity.

| Extra relation available | Word filled | Minimum faces | Unsigned counts at the minimum | Only prime with dependence on those rows |
|---|---|---:|---|---:|
| $a^2$ | $u^3$ | 8 | $3r_1,3r_3,2r_5$ | 2 |
| $u^3$ | $a^2$ | 12 | $6r_2,2r_4,4r_6$ | 3 |

The first four exponent rows are a basis on $a,b,u,v$ [over the integers][basis]. Thus each filling needs the extra relation by the preceding result. In the first row of the table one can also see this directly from the [five-point action](README.md), where $u$ has order five. On rows $1,3,5$ the determinant on $a,b,u$ has absolute value two, and on rows $2,4,6$ the determinant on $a,u,v$ has absolute value three. Each omitted column is zero.

For the sharpest comparison, include both extra relators in a single presentation of $G$. Fill the **same loop** $a^2$ directly by one face, or use the twelve-face filling above. Only the prime two detects dependence in the first support. Only three does in the second. This distinction concerns the rows used in each disc. The full six-row matrix is dependent over every field.

For the lower bounds write $c_i$ for signed counts. Matching the four exponent sums in the first filling gives
$$
(c_1,c_2,c_3,c_4,c_5)=(3-12j,6j,3-12j,-2j,j).
$$
For $j\ne0$ the sum of absolute values exceeds eight. At $j=0$, the fifth face must appear in both orientations, raising six to eight. In the second filling
$$
(c_1,c_2,c_3,c_4,c_6)=(3j,-6,3j,2,4-j).
$$
The sum of absolute values is at least twelve, with equality only at zero. [Lean](Areas.lean) checks both bounds and equality cases given the exponent constraints, counts and the required use of the fifth face in the first case.

The [replay](discs.py) gives matching upper bounds. At each step it rotates and freely reduces a cyclic word, then exchanges a letter for a word using exactly one oriented face. It verifies that the old letter times the inverse replacement is a cyclic rotation of that relator and that the final word is empty after reduction. Such a rotation changes only the conjugating word. The replay also enumerates all dependencies on the used rows for primes through seven.

~~~sh
python3 -B discs.py | diff -u discs.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Areas.lean | diff -u Areas.log -
~~~

See [disc checks](discs.log) and [Lean axioms](Areas.log). The topological argument and passage from group words to counts are written proofs. We did not rebuild the upstream project.

[obstruction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/intro.tex#L41-L45
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/intro.tex#L19-L25
[tower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/tower.tex#L5-L7
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Tower/Presentations.lean#L40-L60
[line]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/group.tex#L39-L51
[inherit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/tower.tex#L11-L25
[vertices]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/group.tex#L13-L36
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Theorems.lean#L17-L25
[conclusions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/theorems.tex#L3-L15
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/module.tex#L3-L8
[braid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/module.tex#L10-L28
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/module.tex#L30-L36
