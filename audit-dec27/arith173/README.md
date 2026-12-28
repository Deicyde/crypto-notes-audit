# Note 173 · Do the extra arithmetic clauses change the search theorem?

**The query cost is exactly the same at every positive input.** At the smallest positive input, the first lift has 56,760 clauses in the paper. Lean's arithmetic representation accepts a **2,038-digit number** of distinct literal triples. We proved an exact recurrence for that number and checked the search bounds in both directions. The discrepancy does not invalidate [Theorem 7.1][separation] or [Theorem 17.5][lower].

## Which statement needs which witness?

[Theorem 7.1][separation] asks for one sentence separating consecutive theories. The [formal statements][statements] ask separately for a sentence and for a search problem. The latter statement alone leaves open which problem it is. [Proposition 17.3 and Theorem 17.5][lower] name a specific construction. A proof about an arbitrary hard search problem would not settle the question about that construction.

The source [interface][interface] has a one-way field, `finds`. Given a solution on a specially relabeled oracle, it returns a false clause of the typed formula. This is the direction [used for the lower bound][hard]. The [construction of those witnesses][witnesses] actually proves more locally, then drops that information from its return type.

[Exact.lean](Exact.lean) retains the equivalences from that construction, and [Witness.lean](Witness.lean) checks the use of that same pair in both separation proofs. In every interpretation supplied by the source's `Numbers` class, for every assignment, the chosen relation says exactly that the answer satisfies [`FalseClause`][answer]. At a nonzero input the chosen sentence's body holds exactly when some accepted arithmetic triple is false. The proof keeps the original size bound on answers and the query guarantee. We make no claim that *every* pair satisfying the weaker interface has these properties.

[The combined result](Conclusion.lean), `ArithCheck173.precise`, fixes the depth $d$ and then chooses one pair of formulas. The universally closed sentence holds in all models of the theory at level $d+2$ and fails in some model at level $d+1$. The same upper and lower conclusions hold for totality of the chosen search relation. The proof uses the [source's model construction and separation argument][proofs]. Its input $a$, target problem $Q$ and query budget $k$ all come **after** the choice of formulas.

## The four searches

For ordinary integers $a>0$, the following four sources admit reductions to exactly the same targets at exactly the same budgets.

| Source | What the solution names |
|---|---|
| Paper construction as represented in [the trimmed family](../trim173/README.md) | A clause of the lift with only the intervening tables specified in [the paper's index sets][layout] |
| [Typed Lean formula][typed] | A clause of the lift with extra table positions in its variable type |
| [Arithmetic family][clauses], represented as a [finite formula](Space.lean) | An ordered triple satisfying the actual predicate `Has` |
| The arithmetic problem chosen above | A natural number encoding a false triple |

The equivalence is pointwise for every $Q$ in the formal language, even without totality, a bound on its solutions or a complexity assumption. [Definition 17.4][lower] chooses one input $b$ for the target. The two Lean types [`SearchReduction`][tree] and [`Reduction`][problem] also allow a tree to choose it using the assignment. [Fixed.lean](Fixed.lean) and [LiteralInput.lean](LiteralInput.lean) check the equivalence again with **each prescribed $b$**. We compare the four sources within each convention. We do not equate the power of the two conventions.

A tree can relabel every query and every answer without adding a level. The difficulty is showing that this works in both directions even on the extra clauses. [Codes](Codes.lean), [Order](Order.lean), [Names](Names.lean) and [Lift](Lift.lean) construct bounded variable names and check all clause forms. Reading the names back recovers every typed variable, including the unused ones. Each clause comes back unchanged because distinct identifiers have distinct literal lists. Conversely, [the original decoder][reader] sends every accepted triple to a typed clause while preserving each literal. [Join](Join.lean) composes these maps with the earlier retraction onto the trimmed family. [Transport](Transport.lean) and [Exact](Exact.lean) carry the input, every oracle bit and every solution tree across the maps. The relabelings can depend on the input size. The proof measures queries and places no running-time bound on computing a relabeling.

For any $\Sigma^b_1$ target provably total at level $d+1$, one positive exponent and one cutoff work simultaneously for all four sources. Both may depend on the target and depth. From the [source inequality][hard] $a\le(k+2)^c$, the proof takes $a_0=3^c+1$ and $\varepsilon=1/(2(c+1))$, giving $k\ge a^\varepsilon$. The [earlier exponent check](../search173/README.md) explains the asymptotic step.

## Counting the difference

The arithmetic file [explicitly describes the spare tables][clauses]. A chain is created for **every** number through the previous bound, including addresses that never occurred. This differs from the [extra table positions in finding 93](../../v1-audit/173/README.md). Here we count actual accepted triples, with order and repeated literals retained. A triple is counted only once, regardless of how many witnesses certify it.

Set $K=10a^2+1$. The [arithmetic address bound][bound] starts with $B_{-1}=0$. To compute $B_d$, start at $B_{d-1}+K+a$ and apply $u\mapsto8u^2+2u+3$ ten times. This follows from the [pair code][codes] and the [bound used by each family][uniform]. Let $A_d$ count accepted triples and $C_d$ count typed clause identifiers. The base counts agree at $a+a^3+a(a+2)$. Write $L=(V+3C)a$. The next clause count is

$$
F(V,C)=Ka+2LK(K+2)+2LK^2(K-1)+2LK^2a+6CaK^2+CK.
$$

[Sizes.lean](Sizes.lean) identifies the six blocks with the six typed constructors. Thus $C_{d+1}=F(V_d,C_d)$ using the typed variable count $V_d$. [BaseCount](BaseCount.lean), [Surj](Surj.lean) and [Recurrence](Recurrence.lean) prove $A_{d+1}=F(B_d+1,A_d)$. The last equality needs both directions. Every allowed triple has a typed preimage once the previous variables range over the entire address interval, and encoding these typed clauses never merges two identifiers.

At $a=1$ the old typed counts are $V_0=3$ and $C_0=5$. Lean proves the first arithmetic count is exactly $2948 B_0+50864$, an excess of $2948(B_0-2)$ over 56,760. [The integer cross-check](counts.py) enumerates all six typed blocks at this point. It evaluates the exact arithmetic recurrence without enumerating the padded set and checks the first-lift difference for $1\le a\le32$. [The log](counts.log) gives the bit and decimal lengths. This strengthens the lower estimate in the [earlier verifier analysis](../../v1-audit/173/Answers.md).

More generally, put $U=16a^2$. [Padding](Padding.lean), [Estimate](Estimate.lean) and [Growth](Growth.lean) prove for every $a\ge1$ and $t\ge1$

$$
C_t\,U^{1024^t-6(t+1)} < A_t .
$$

The same holds with the trimmed count in place of $C_t$. Each old address supplies a distinct split clause. This gives the large lower bound on actual triples even without the exact recurrence. The ratio grows without bound as $a$ grows at any fixed positive depth. This is consistent with [polynomial size at fixed depth][uniform].

[A second construction](../active173/README.md) removes the chains for unused numbers in every lift and rechecks the induction argument in arbitrary models. It gives two witnesses with different answers on one assignment and identical query budgets.

## Boundary and scope

* [The printed convention][definition] gives a positive literal an even code. [Lean][codes] gives it an odd code. [Witness.lean](Witness.lean) checks the conversion and the resulting falsity test on the naturals.
* [The family is defined for positive inputs][definition]. At zero, [Zero.lean](Zero.lean) proves both clause sets empty. The arithmetic problem accepts exactly the special answer zero and admits a reduction at every budget. The typed search requires a clause-valued solution tree and therefore admits no reduction there. The [paper's auxiliary predicate][zerotext] read by itself accepts every answer at zero. This would fail Lean's [all-answers bound][problem]. The paper can use a separate witness bound, as in [Skelley and Thapen's definition of search problems, p. 4](https://users.math.cas.cz/~thapen/provably.pdf#page=4). The zero normalization leaves both stated separations intact.
* The [formalization notes][formal] specify Buss's original language, semantic entailment and the exclusion of the game-induction restatement. The [paper][definition] discusses eliminating extra polynomial-time function symbols. This check does not mechanize that elimination. The all-model result here refers to the arithmetic predicate. The tree comparisons over the naturals do not themselves identify the paper's consecutive numbering with the padded coding inside nonstandard models.

## Replay

Use Lean 4.34.1, the full audit checkout and [the pinned source][pin]. Set both paths to absolute paths.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
CHECK="$AUDIT/audit-dec27/arith173"
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build $(python3 -I -B "$CHECK/bundle.py" "$SOURCE" --imports)
lake env sh "$CHECK/replay.sh" "$SOURCE"
python3 -I -B "$CHECK/counts.py" | diff -u "$CHECK/counts.log" -
~~~

[The runner](replay.sh) builds three fresh units. [bundle.py](bundle.py) reads 42 modules from the pinned Git objects, hoists their imports and wraps each body in a section. Only this upstream unit has linting disabled. [merge.py](merge.py) recompiles the [previous comparison](../trim173/assemble.py) and requires its 101 reports to match. [assemble.py](assemble.py) joins the 20 new modules in dependency order. Warnings are fatal. The runner checks the number of axiom reports and compares the result to the [individual runs](expected.log). The [fresh replay](verified.log) matched all 114 reports.

[separation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/reach.tex#L7-L10
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L9-L26
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L28-L57
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L83-L102
[zerotext]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L169-L174
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/formal.tex#L3-L5
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L54-L70
[interface]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L68-L77
[witnesses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L79-L107
[answer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L22-L37
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic.lean#L17-L37
[proofs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic.lean#L52-L80
[typed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/Lift.lean#L91-L110
[clauses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Clauses.lean#L3-L35
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/FalseClause.lean#L9-L23
[problem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/BoundedArithmetic.lean#L143-L167
[reader]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/DecodingLift.lean#L124-L136
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Uniform.lean#L25-L29
[codes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Codes.lean#L11-L28
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Uniform.lean#L113-L150
[pin]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
