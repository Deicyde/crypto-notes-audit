# Note 167 · How many unknowns per equation make the lower bound possible?

**Two are tractable. Three suffice for the exponential lower bound.** This comparison holds for every fixed modulus $p>1$, including composite moduli. It checks the same input relations, parallel updates and active-object count used in Theorems 1.1 and 1.2. We found no specification defect.

* With **at most two** unknowns per equation, a single choiceless program decides solvability in polynomially many steps. Only the input atoms and the two truth values are ever active. There can still be quadratically many Boolean memory locations.
* With **exactly three distinct** unknowns per equation, there are pairs of systems on which every fixed program giving different answers needs exponentially many active objects in the cube root of input size, on **both** systems. Every nonzero coefficient is $+1$ or $-1$. The two matrices are identical. There are no repeated row supports or repeated column supports. Modulo two this gives equations of the form $x+y+z=b$.

The [paper][paper] uses primes and at most six unknowns per equation. [Lean][stmt] allows every modulus greater than one. The result above is an additional consequence and a sharp boundary for **row size**. The [earlier program-size comparison](../../v1-audit/167/README.md) changes the program with the budget. This check keeps one program fixed as in the theorem.

## Which inputs and machines?

The [linear vocabulary][inputs] uses a unary relation for each possible right-hand side and a binary relation for each **nonzero** coefficient. An equation is an atom bearing a right-hand side. All other atoms are unknowns. Missing coefficients are zero. The [validity checks][valid] exclude conflicting labels and coefficients going between the wrong sorts of atoms. [Solvability on genuine systems][genuine] is unchanged by relabeling or the zero rows and columns introduced in the Turing machine's table representation.

The [machine in the paper][machine] and [its formal specification][memory] charge active **objects**. An array indexed by pairs of input atoms with Boolean entries contributes no further objects. An array of encoded pairs stored as values could cost more. Every update in a parallel round reads the old state. Conflicting values assigned to one location cancel the whole round. The construction below writes each location at most once.

## Why two are enough for a small program

Reject malformed relation tables, equations with more than two nonzero coefficients, and equations $0=b$ with $b\ne0$. For each ordered pair of unknowns $i,j$, keep a table $R_{ij}$ of allowed pairs of residues. Initially include $(a,b)$ if assigning $i=a,j=b$ satisfies every row supported on a subset of $\{i,j\}$. For $i=j$ require $a=b$ and evaluate the one coordinate only once. Include both orders of every pair.

In parallel replace every table by

$$R'_{ij}(a,b)\iff R_{ij}(a,b)\ \land\ \forall k\ \exists c\ \big(R_{ik}(a,c)\land R_{jk}(b,c)\big).$$

Here $k$ ranges over **all** unknowns, including $i,j$. Iterate until no entry changes. Accept if every diagonal table has a surviving value. With no unknowns, the initial zero-row check already decides solvability.

For example, modulo six take $2(x-y)=0$, $2(y-z)=0$ and $2(x-z)=2$. Each equation separately allows all six values of each variable. The first two force $x=z$ modulo three and the third forbids it. Retaining pairs makes the conflict visible without dividing by two modulo six.

### Why surviving pairs really do extend

Every solution survives each round. Conversely, the initial tables are empty or cosets of additive subgroups of $(\mathbb Z/p)^2$. Each condition in the update intersects inverse images of two such cosets in three coordinates and projects to two coordinates. Inverse images, intersections and projections preserve this description, allowing the empty set. For instance a nonempty intersection is the translate, by any common element, of the intersection of the underlying subgroups. This argument never requires inverses for nonzero coefficients.

At the fixed point, consider any assignment on some of the unknowns respecting every pair among them, including the diagonal. To add an unknown $k$, each assigned $i$ allows a set

$$B_i=\{c:R_{ik}(a_i,c)\}.$$

These sets meet pairwise by the update, including each set with itself. Fixing the first coordinate and projecting the second shows that each is a coset of a subgroup of the **cyclic** group $\mathbb Z/p$. Thus each imposes a congruence modulo a divisor of $p$. Such a finite collection has a common value whenever it meets pairwise. In each prime-power component, take the strongest congruence imposed there. It agrees with all the weaker ones by pairwise intersection. Combine the components by the Chinese remainder theorem.

An equivalent argument used in [Arity.lean](Arity.lean) takes the majority digit separately at each prime-power component, using the first digit when all three differ. Any congruence satisfied by two of the arguments holds of the result, since it prescribes only initial low digits in each component. For three or more constraints, remove one of the first three in turn. Induction gives three values each meeting the other constraints. Each constraint holds for at least two of these values, so the digit majority satisfies all of them. This operation is used only in the correctness proof.

The table remains symmetric under swapping the coordinates and their variables. A surviving pair has both endpoints on their own diagonals by taking $k=i$ and $k=j$ in the update. So a common value extends the assignment. For the first variable choose any surviving diagonal value. Repeating this argument proves existence of a complete assignment. The program makes no choices and outputs only the decision.

### Why this fits the actual machine

For fixed $p$ use $p^2$ binary dynamic function symbols, one for each possible residue pair. The locations are indexed directly by two atoms. The [syntax and evaluation rules][syntax] implement existential quantification over atoms by the comprehension collecting $0$ for each witness. The result is $1=\{0\}$ when a witness exists and $0=\varnothing$ otherwise. Negation implements universal quantification. Residue tests and quantification over residues expand to fixed Boolean formulas. All preliminary checks and the initial pair test are expressible this way.

Use a nullary Boolean phase flag to separate initialization from iteration. Parallel loops over ordered pairs write the new bits, each from its own formula. The loops range over input atoms and test by the right-hand-side relations which ones are unknowns. Combine finitely many rules using a loop over $\{0,1\}$ and a conditional. At a fixed point, detected by comparing each old bit to its proposed value, set the separate halt and output registers. At most $p^2n^2$ strict deletion rounds are possible on $n$ atoms. All array indices are atoms and all stored values are Boolean. The [critical set and its transitive closure][memory] are always exactly the $n$ atoms plus $0,1$, even across the entire run. The temporary range of a loop is never stored. This is one polynomially bounded program on **all** tables, including malformed ones.

## Why exactly three can already be hard

A change of equations that preserves solvability can still give a choiceless machine more power. To transfer the lower bound we have to check [the original grid-family hypotheses][family] on the changed inputs.

Fix a grid side $m\ge1$. At a vertex $v$ the [source equation][system] contains exactly one compatible unknown for each incident edge, with the sign of that edge in the boundary. This follows from [the coefficient formula][coeff] and [extension of local labels][action]. There are [between three and six such edges][degree]. Order the incident edges by coordinate direction and then by whether they enter or leave $v$. This order is used to **construct** the inputs. The program receives no order in the basic construction.

For an equation atom $q$ with $k$ signed summands $a_1,\ldots,a_k$ and right-hand side $b$, retain the equation if $k=3$. Otherwise replace the first two summands by a fresh variable $z$, add $a_1+a_2-z=0$, and continue on $z+a_3+\cdots+a_k=b$. Each new variable is private to the original row, with a position tag distinguishing the steps. In the resulting system each new variable occurs in exactly two successive equations. The old assignment extends uniquely along the chain precisely when it satisfies the old row. All new rows contain exactly three distinct unknowns. A row creates $k-2$ equations and $k-3$ fresh unknowns, between one and seven atoms altogether. The [original size bounds][size] therefore give

$$m^3\le n\le 7\cdot 32p^{18}m^3.$$

**No duplicate supports.** In an unchanged three-term row, the incident edges identify the common vertex. Their unknowns record all incident edge values and every face label at that vertex, since each such face contains two of the incident edges. Thus the row is determined. The split rows each contain a private variable identifying their parent and have different old summands within that parent. A private variable's column is identified by its two adjacent rows. An old unknown occurs at both endpoints of its edge, since its labels extend to local assignments there. It cannot have the same support as a private variable. Different edges have different endpoint sets, and two different unknowns on one edge cannot occur in the same original row. This also bounds each old column by $2p^{18}$ occurrences, using [the endpoint count][size].

**Action on the added atoms.** Keep the old unknowns. Give each new equation and each private variable the cell $\{v\}$ of its parent $q$ and let $g$ act by $(q,j)\mapsto(gq,j)$, with separate tags for the two kinds of atom. The action [preserves the underlying vertex and edge][tag], so the allowed tags and incident-edge order are unchanged. The atom has an incident edge, and a translation fixes it **if and only if** it fixes its parent. This is exactly the translation condition in [GridAtoms][family]. Introducing individually fixed auxiliary atoms would not have the same justification.

**Equivariance and locality.** The [coefficient and right-hand-side laws][laws] preserve each signed old term in its designated position and take the final right-hand side for $c$ to that for $c+\partial\phi$ at the transformed parent. The new connecting coefficients and intermediate zero right-hand sides are constant. Changing $c$ at one vertex affects only final right-hand sides of rows located at that vertex. These checks give both required fields of [GridFamily][family]. The same argument permits a fixed preorder comparing the underlying cells, as in [the ordered construction][order].

Now use the untwisted chain and the twist at the origin. [Their solvability differs][solvable], and all coefficients are independent of the twist. The [general lower bound][bound] fixes a positive $\varepsilon$ for a fixed program **before** quantifying over grid families. If either run had every state at or below $2^{\varepsilon m}$ active objects, [agreement of runs][agree] would force equal acceptance on both. Thus each run needs a state above that threshold whenever the answers differ, as in [the source deduction][deduce]. Those states may occur at different times. This applies even to a program required to be correct only on the three-term systems. A polynomial object cutoff with rejection on overflow also fails, by the [same-run argument for cutoffs][cutoff]. No bound on the number of steps is needed for that conclusion.

## Reproduction and scope

Run from this directory with Lean 4.34.1 through elan and Python 3.10 or later.

~~~sh
sh replay.sh
~~~

[The runner](replay.sh) checks [eight axiom reports](expected.log) for [the Std proofs](Arity.lean). They cover preservation of solutions and symmetry by pruning, the fixed-point conditions, simultaneous intersection under the stated absorption hypothesis, extension of partial assignments, the split-row equivalence and the size factor. [The finite tests](check.py) compare 16,007 systems with exhaustive solution sets and their pair projections, check the digit operation on 89,999 triples, and test 3,168 local grid transformations and row splits. See [the log](check.log).

The arithmetic argument for cyclic groups, the translation to program syntax, the group action on new atoms and the application of the source theorem are written proofs. The tests do not import Mathlib, execute a full choiceless program or rebuild the upstream lower bound.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/intro.tex#L13-L26
[stmt]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Statements.lean#L30-L47
[inputs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L249-L286
[valid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Gauss.lean#L21-L29
[genuine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Gauss.lean#L103-L130
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/model.tex#L48-L64
[memory]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L167-L213
[syntax]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Definitions.lean#L81-L165
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/GridFamilies.lean#L75-L97
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Construction.lean#L54-L77
[coeff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Systems/Equations.lean#L9-L26
[action]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Systems/Action.lean#L9-L27
[tag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Systems/Action.lean#L57-L81
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Grid/Cells.lean#L49-L79
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Systems/Size.lean#L14-L42
[laws]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Systems.lean#L42-L70
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Systems.lean#L72-L83
[solvable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Systems.lean#L17-L36
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/LowerBound.lean#L52-L67
[agree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/LowerBound/SameRun.lean#L7-L12
[deduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Theorems.lean#L30-L44
[cutoff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/LowerBound.lean#L87-L106
