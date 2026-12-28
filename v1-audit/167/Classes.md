# Note 167 · Does the class-two promise require extra input?

**Theorem 1.3(b) survives.** The extra relations in the proof do real work. In the smallest binary cube, the induced group of one color has 40,320 permutations before the extra relation and 32 after it. The whole input has exactly 131,072 automorphisms either way. Counting how global maps act on a color could therefore give the wrong answer to the theorem's membership test.

There is a sharper distinction for odd primes. Any expansion of the ordered equation structure on the same elements and colors that preserves all its automorphisms must fail the class-two test. The proof really uses the freedom to supply extra relations. Both the [printed theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/intro.tex#L34-L43) and [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Statements.lean#L71-L76) allow this. They quantify over a vocabulary for each prime and test the [induced substructure](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L309-L320). Neither requires recovery of the extra relations from the equations.

## Which maps survive?

Fix a [positive grid side](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/systems.tex#L5-L20), a prime $p$ and the order of the edge colors. Use $V,E,F$ for the numbers of vertices, edges and square faces. An edge $e$ belongs to $2\le t\le4$ faces. Its atoms have coordinates $(x,z)$ in $\mathbb F_p^t\times\mathbb F_p$. In a [row at a vertex](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/systems.tex#L25-L40) the incident edges carry compatible face coordinates from a common labeling $r$, independent vertical labels $z_e$, and signed coefficients $[v:e]$. The right side is $(\partial z)_v-c_v$.

This description applies to both encodings. In [Lean's six-slot version](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Colors/Forms.lean#L25-L44), test the left side on the indicator of each unknown. After collecting equal slots the coefficient vector is exact. Conversely every row has a padded representation. Thus an atom permutation preserves the rows precisely when it preserves all their presentations. When reading supports below, one can select presentations in which nonzero slots use distinct unknowns, ignoring zero padding.

First forget the listing relations. The preorder fixes each edge color setwise. Inside a single color the preorder is universal and [no equation survives](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Colors/Forms.lean#L118-L127), so every permutation of its $p^{t+1}$ atoms is an automorphism of the induced structure. Globally, every isomorphism from twist $c$ to twist $c'$ has the following form, with $[e:f]$ the oriented boundary coefficient.

$$
r'_f=\pi_f(r_f),\qquad
z'_e=z_e+\phi_e+\sum_{f\supset e}[e:f]h_f(r_f),\qquad
\partial\phi=c'-c .
$$

Here $\pi_f$ is an arbitrary field-set permutation and $h_f$ is any function vanishing at zero. To see completeness, use four observations.

1. A row's edge colors determine its vertex. Distinct stars share at most one edge and each star has at least three. Two adjacent sides of a square occur together with specified atoms in some row exactly when their common face coordinate agrees. They share only that face. The resulting partitions of each color force the same permutation of this coordinate around the square.
2. Varying just $z_e$ changes the right side with nonzero slope $[v:e]$. All other atoms stay fixed. The image vertical label must therefore be $z_e+U_e(x)$. The vertex identities give $\partial U(r)=c'-c$ for every labeling.
3. Vary two different face labels incident to $e$ and take the alternating sum at the four corners of this rectangle in the vertex identity. No other edge lies on both faces. All mixed differences of $U_e$ vanish. Changing the coordinates successively from zero therefore writes it as its constant part plus a sum of single-coordinate functions vanishing at zero.
4. At zero the constants give $\phi$. Changing one face alone gives a cycle supported on its four sides. At each corner the two signed contributions cancel, forcing a common multiple of that face's boundary. This gives $h_f$. Conversely these formulas preserve all rows because each such boundary is a cycle.

The [paper listing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/theorems.tex#L35-L43) is bijective. The [Lean listing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Colors/Forms.lean#L54-L82) is surjective with length $p^5$. In both cases a permutation preserving its orbit agrees on every atom with a member of the [specified action](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/systems.tex#L51-L72), exactly as in [the formal surjectivity proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Colors/Forms.lean#L128-L151). On a color this gives precisely

$$
D_t=\{(x,z)\mapsto(x+b,z+u\cdot x+w)\}.
$$

All $p^{2t+1}$ parameter choices are distinct. Commutators are central vertical shifts, and translating one face coordinate and adding that coordinate to $z$ give a nonidentity commutator. Every such local map even extends globally at fixed $c$, since one may supply $w$ by a multiple of the boundary of any incident face. The listing retains precisely translations for $\pi_f$ and linear functions for $h_f$. Connectedness gives cycle dimension $E-V+1$, hence the two global automorphism counts are

$$
(p!)^F p^{E-V+1+(p-1)F}\quad\text{and}\quad p^{E-V+1+2F}.
$$

## Is a choice unavoidable?

For odd $p$, take $h_f(s)=s^2$ on one face only. Its restriction to an incident edge adds the square of a coordinate to $z$, up to sign. Commuting with a unit translation in that coordinate twice gives a nonzero vertical shift of magnitude $2$ up to sign. These maps already act globally without the listing. Any isomorphism-invariant way of adding relations on this universe must retain them, so the induced group cannot have central commutators. This works at every grid size and for every twist.

For $p=2$ the formulas give identical global groups. Here the class-two condition can even be recovered by first-order relations from the ordered rows. The following direct check isolates what the listing accomplishes.

* Order the neighboring colors of $e$ by the preorder, recognizing neighbors by co-occurrence in a row. There are at most ten. For each position, test whether two atoms of $e$ can each occur with the same atom of that neighbor in possibly different rows. For a missing position, use the empty relation. For an existing one, the test is universal for collinear neighbors and equality on the shared face bit otherwise. Every face bit is tested. The surviving maps are $(x,z)\mapsto(x+b,z+L(x))$ for arbitrary $L$.
* On four atoms of one color ask for four rows with the same star, one containing each atom at that color. Require their right sides to sum to zero and the four entries at every other color to pair off into equal atoms, allowing different pairings at different colors. This says exactly that the four atoms sum to zero as vectors. Each incident face bit appears at another edge of that star, and the other vertical terms cancel. Conversely set all unconstrained face labels and all other vertical labels to zero. Each other edge shares at most one face with $e$, so its entries pair off. The four twist terms cancel.
* These tests are first-order because the number of slots, stars per edge, neighbors and field elements is bounded. The four-point condition forces $L(x+y)=L(x)+L(y)+L(0)$, giving precisely $D_t$. Arity four is necessary for such an invariant expansion. On any tuple of at most three atoms the shear $z\mapsto z+x_1x_2$ agrees with some member of $D_t$, since any three distinct binary vectors are affinely independent. Thus every invariant relation of arity at most three on the class preserves that shear. Its commutator with the first translation adds $x_2$, which fails to commute with the second translation.

**Impact.** The source chooses the listing separately for each edge, once for all twists. Its orbit is unchanged by every required map between twists. It therefore meets [both grid-family conditions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/systems.tex#L78-L93). The [polynomial-time property](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Colors/Properties.lean#L71-L96) ignores the listing, and [the separation proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Colors.lean#L32-L50) only needs membership of the chosen inputs. No missing implication was found.

## Checks and limits

[Python](classes.py) enumerates the actual one-cube rows at zero twist for primes 2, 3 and 5, verifies the square shift on all of them and computes the shift dimensions by modular elimination. It checks all 64 binary face flips, all 2,048 binary shift solutions and all 40,320 permutations of one binary color. The last check compares the padded listing, individual tuple orbits and the relations recovered from one corner. The [counts](cube.log) for entire groups use the proved factorization. Only the local permutations were exhaustively enumerated. [Lean](Classes.lean) checks the rectangle identity and the two commutator calculations only. The grid and definability arguments above are mathematical proofs by hand. See the [axiom output](Classes.log).

With Mathlib for Lean 4.34.1 on the search path, run

~~~sh
python3 -B classes.py | diff -u cube.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Classes.lean | diff -u Classes.log -
~~~
