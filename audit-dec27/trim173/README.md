# Note 173 · Can the clause discrepancy change the depth separation?

**No. The two named formulas have exactly the same attainable refutation sizes in the formal proof systems.** For $n\ge2$ and $1\le k\le n$, their clause sets can agree at $d=0$ and must differ for every $d\ge1$. The proof comparison holds with arbitrary injective numbering of variables and arbitrary repetition of whole clauses. The comparison uses the [source formulas][families], [main theorems][main] and their [actual proof parameters][uses].

Two earlier findings need to be read together.

* [Finding 34](../../finding-34/README.md) shows that the renaming predicate for general 3-CNFs forgets multiplicity. **No two distinct clause identifiers can collapse on the actual separating families.** Their ordered triples are all different. Additional copies are still possible.
* [Finding 93](../../v1-audit/173/README.md) identifies two extra color tables on every chain. Their variables acquire clauses of their own in later rounds. From the second lift on, no choice of injective names or clause repetitions can make the two clause sets equal. The minimum number of distinct triples that must be dropped from the larger set is exactly the difference between the clause counts.

For $d=1,k=1,n=2$ the minimum deletion count is **153,119,899,639,684,993,830,220,871,371,849,728**. That is less than one part in $10^{18}$ of the paper’s clause count at these parameters. Fixing $n,k$ and letting $d$ increase gives the opposite extreme. The [unbounded ratio estimate](../../v1-audit/173/Growth.md) tends to infinity, so the fraction of distinct triples that must be dropped tends to one. The exact equality of attainable proof costs holds throughout. [counts.py](counts.py) independently computes the first example in two ways and checks 924 parameter triples. The limiting argument uses the earlier recurrence proof.

## What a listing can and cannot change

The comparison uses ordered triples of signed literals. Reversing two literals can change the triple even though it leaves the truth function unchanged.

[Distinct.lean](Distinct.lean) recovers a lifted clause identifier from the **first and third literals alone**. The first variable identifies a root, a carried row, a split auxiliary or a matching. On split clauses its sign and index distinguish the initial, intermediate and final pieces. For a matching, the third variable distinguishes an exclusion, a color comparison and a value comparison. In an exclusion, the coordinate that changes identifies the direction because the two partners are unequal. In a value comparison, the third literal carries the sign even when the starting value is negated. Positive $q$ ensures that the row clause itself reads a carried value. This works for arbitrary input formulas, including repeated input clauses.

Let $C$ denote the number of clause identifiers in one of these lifted formulas. [Count.lean](Count.lean) and [Sharp.lean](Sharp.lean) prove that for any fixed injective naming the possible literal counts are precisely $3(C+r)$ for $r=0,1,2,\ldots$. Every representation contains exactly $C$ distinct triples. The minimum is attained exactly by repetition-free lists. The [earlier example](../../theorem-examples/README.md#note-173--repeating-a-clause-changes-size) for general 3-CNFs still applies to the general predicate.

The two constructions have the same number of clauses at $d=0$. At $d\ge1$, take an extra color variable at position zero of a preliminary chain. In the next lift its root-to-variable chain has a same-color clause missing from the embedded paper family. [Gap.lean](Gap.lean) proves strict inequality of the clause counts for every such $d$. Under arbitrary names the smaller family can share at most its own number of distinct triples with the larger one. [Filter.lean](Filter.lean) attains this bound by inheriting names and taking a sublist. [Sharp.lean](Sharp.lean) proves the optimal deletion count and the impossibility of a shared list.

## Which formulas are compared?

Start with the same [ordering principle][op]. In one lift the [paper][construction] puts interior tables only at the $q-1$ positions strictly between the endpoints. The [Lean type][types] has inner-table tags also at positions zero and $q$. However, the [actual indexing function][table] returns the source or target table when a path reaches an endpoint. [Trim.lean](Trim.lean) retains precisely the variables of the published formal lift other than the colors of those two extra inner tags. Here "two" refers to the intended positive values of $q$. The row and color indices and all clause identifiers are unchanged. No quotient by semantic equivalence, reordering, deduplication or omission of tautologies is involved in this operation.

The crucial point is to apply this deletion **within each round**. Trimming just the outer lift leaves clauses generated from extra variables in prior rounds. [Iterate.lean](Iterate.lean) uses the [printed parameters][parameters] at every step, and compares the result with the actual [separating and eta families][families].

## Why the proof translations work

A map in [Maps.lean](Maps.lean) sends variables to variables and clause identifiers to clause identifiers. It preserves the sign and variable of every signed literal after applying the variable map, in each of the three positions separately. A map can identify variables. Two such maps in opposite directions suffice.

* For one lift with a fixed input, every variable read by every native clause is retained. This checks all six constructors, the split pieces, both directions of a matching and both endpoint tests. The inclusion therefore works. For the reverse map send any deleted color to the same row and color of the root. No literal reads it in this round.
* For different input formulas, [Functor.lean](Functor.lean) maps variables and clauses of the full lift using the input map. A clause chain remembers the position of the literal, which the map preserves. Row indices do not change, so the unequal partners in an exclusion clause remain unequal. Source tables of clause chains depend on the original variable. The signed-literal identity ensures these indices and the possibly negated starting values agree.
* Compose these operations in each direction. When an extra variable has acquired clauses in the next round, its entire chain maps onto the corresponding root-color variable’s chain. This is why a variable substitution continues to work even after the two formulas have different clause sets.

For a [numbered formula][renaming], each side names its own variables injectively with natural numbers. Extend the variable map to a function on all natural numbers for the auxiliary variables of a derivation. The membership equivalence in `Renamed` is enough to send every input clause to an input clause. Neither the number nor the order of occurrences of a whole clause matters to this step.

[Retract.lean](Retract.lean) proves a stronger property. Embedding the paper’s formula into the formal one and then projecting it back fixes every variable **and every clause identifier**. The proof works recursively down to the ordering principle. The map back can merge names outside the embedded copy.

| Result checked | What survives the two maps |
|---|---|
| [Theorems 1.1 and 1.2][paper] | [LK.lean](LK.lean) preserves all attainable symbol counts at each depth and each bottom fan-in. [Filter.lean](Filter.lean) retains the numerical budget $N$ and both proof bounds for the depth witness at $(d-1,n,n)$. |
| [Corollary 15.5][other] | [Resolution.lean](Resolution.lean) preserves the pair consisting of line count and symbol count simultaneously at every width. This matters because the formal lower bound counts lines. |
| [Theorem 16.1][other] | [Frege.lean](Frege.lean) preserves each line’s depth and symbol count in order and the total cost, in both directions. The input family is fixed before the proof system. The depth allowance in the theorem may depend on the system. |

Exact equality here concerns the **native proof definitions**. For example, LK lines use lists, and the paper also describes lines using sets. The [separate set argument](../clauses173/README.md) treats that distinction. The [Frege input rule][fregerule] allows repetitions, permutations and any parenthesization of a clause. This strengthens the formal lower bound. The [actual upper-bound simulation][imitate] introduces the fixed input-clause formula in literal order. If the supplied native derivation contains zero, omit newer lines to end at zero, using the [newest-first convention][dag]. These statements do not claim that all variants of proof syntax have identical symbol counts.

## The numerical bounds use two different size measures

The [paper][size] counts declared variables plus clause identifiers, $P=V+C$. The [formal statement][main] uses the number of literal occurrences in a numbered list, $L$. Simply comparing two arbitrary list lengths would not settle either bound.

[Budget.lean](Budget.lean) injects **every** variable of the full lifted formula, including unused ones, into its clause identifiers, for $q>0$ and $K\ge2$. The assigned clause need not contain that variable. For instance, the packing uses final pieces of partner clauses for main-table colors, initial and intermediate pieces for splitting auxiliaries, and separate signs of color comparisons for interior colors and matchings. The reverse decoder verifies the injection. Thus $V\le C$. For the trimmed formula the variable set only shrinks in that last step, with the same clause identifiers for the same input.

Write $P_{\rm paper}$ for the paper’s measure on the trimmed family. Its variables and identifiers inject into those of the full family, and the full family has distinct triples. Hence [Bounds.lean](Bounds.lean) proves, for **every** valid numbering of the full family,

$$
n^{d+1}\le P_{\rm paper},\qquad
3 P_{\rm paper}\le 2 L_{\rm full}.
$$

In particular the original budget $N$ in Theorem 1.1 suffices even after converting to the paper’s size convention.

There is a lower bound independent of repetition for either listing as well. Put $h=8n$, $D=kh$, $m=Dh$. The $m$ diagonal variables of the ordering principle are distinct. In each of the first $d$ trimmed lifts, value variables alone give at least $n$ new variables per previous variable. For each variable just before the outer lift, take its root chain and a same-color clause with first link, rows zero, color zero and a fixed sign. The first matching literal identifies the original variable. [Size.lean](Size.lean) proves that even a fully deduplicated target list has at least $n^{d+1}$ literal occurrences. [Filtering](Filter.lean) gives the same floor for every listing of the original family.

[Transfer.lean](Transfer.lean) uses the [actual LK upper estimate][upper] $n^{e(d+1)}$ before it is converted to a power of input length. For the trimmed family this implies the same exponent $e$ under both measures, while the lower bound stays $2^n$. For [the Frege application][uses] at $(d-1,1,n)$ the floor is $n^d$. The [simulation][simulation] of exponent $t$ costs at most $(n^{ed}+1)^t$. This is bounded by the smaller input measure raised to $(e+1)t$, with the same simulated proof depth $d+t$. Enlarging a single system-dependent constant covers both quantities. These transport results take the indicated source proof bounds as hypotheses.

## Generation and scope

The [source program][printer] enumerates inner tags over the entire interval from zero to $q$. Restrict that loop to strict interior positions **before renumbering at every stage**. The lookup function at the endpoints already returns the source and target. The numbered clause list still has three literals per clause. As in [the total implementation][time], use $k'=\max(k,1)$ and $n'=\max(n,k,2)$ outside the requested range. The earlier [stage weight bounds][weights] continue to hold because the modified variable loop only shrinks at a fixed input, and the bounds for the next stage use monotone estimates in the preceding weight. Put $B=(n')^{d+1}$. Each build-stage listing has weight at most $B^{192}$ and the final output has at least $B$ literal occurrences. This also covers the number of stages and the unary parameter lengths. The [follow-up proof](../print173/README.md) implements this printer, verifies its running time under both size conventions and instantiates all four separation theorems. The sublist operation used in the proofs is not a printer implementation.

## Replay

Use Lean 4.34.1 and the [pinned checkout][pin]. With absolute paths for both roots, run

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build DepthHierarchy.Formulas.Lift DepthHierarchy.Definitions.OtherSystems DepthHierarchy.Numbering.Listing
lake env sh "$AUDIT/audit-dec27/trim173/replay.sh" "$SOURCE"
cd "$AUDIT/audit-dec27/trim173"
python3 -I -B counts.py | diff -u counts.log -
~~~

The [assembler](assemble.py) joins 17 modules in dependency order, retaining the imports of the upstream definitions. The [runner](replay.sh) checks the source pin, rejects placeholders and warnings, and reproduces [101 axiom reports](expected.log). They matched the individually compiled modules and the [fresh replay](verified.log). The [integer log](counts.log) is separate. The package checks the maps and proof translations on the original definitions. It does not reprove the upstream separation theorems or the runtime of a changed printer.

[op]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/Ordering.lean#L11-L31
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lift.tex#L11-L54
[types]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/Lift.lean#L15-L45
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/Lift.lean#L49-L81
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lift.tex#L95-L110
[families]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/Lift.lean#L93-L110
[renaming]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/ThreeCNF.lean#L15-L42
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L17-L54
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/intro.tex#L11-L32
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/setup.tex#L3-L7
[uses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L20-L118
[other]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lower.tex#L78-L105
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/UpperBound.lean#L99-L107
[simulation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Simulation/Frege.lean#L174-L197
[imitate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Simulation/Frege.lean#L131-L143
[printer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering/Program.lean#L24-L82
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering.lean#L120-L135
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering.lean#L54-L84
[fregerule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L52-L90
[dag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L9-L15
[pin]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
