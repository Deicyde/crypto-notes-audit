# Note 181 · What can a caller learn from the printed residues?

**On a single identity input, a program meeting Theorem 3.1 can disagree with the true invariant at every missing period.** There can be arbitrarily many such periods. With $r$ of them, exactly $2^r$ different tuples of reduced residues are possible for that input across valid programs. The same example realizes all those tuples as true invariants of different conjugacy-induced maps.

This is a limit on what the output promises, **not a defect in Theorem 3.1**. The [paper][paper] asks for the class. [Lean][formal] separately specifies unique invariants and a program that prints *a representative of their class*. Following the proof more closely shows how to compute the exact missing coordinates as well. The [decision theorem][decision] and [test for realizability][main] only need the class.

## A small example and an unbounded family

In the 186-vertex example the missing periods are 2 and 6. The true residues of the identity are $(0,0)$. A valid class computation can print $(1,3)$ instead.

| Which cycles a graph symmetry exchanges | True entry modulo 2 | True entry modulo 6 | Class |
| --- | ---: | ---: | ---: |
| Neither pair | 0 | 0 | 0 |
| Two fixed points | 1 | 0 | 0 |
| Two 3-cycles | 0 | 3 | 0 |
| Both pairs | 1 | 3 | 0 |

Here is the construction for every $r\ge1$. Set $M=4r-2$ and let $D=\{2,6,\ldots,M\}$.

1. Start with a hub. For each $1\le k\le M$ outside $D$, plant two disjoint directed cycles of length $k$. Join a chosen vertex of each cycle to the hub by an outgoing path and a return path, each of length $M+1$.
2. Add a directed cycle through the hub of each length $M+1,\ldots,2M+1$. Use new internal vertices for every path and added cycle. The graph has $O(r^2)$ vertices.
3. Every nonempty walk returning to the hub takes more than $M$ steps. A shorter periodic orbit must stay on a planted cycle. So through $M$ the orbit counts are precisely zero on $D$ and two elsewhere.

For $n>M$, write $n=q(M+1)+s$ with $0\le s\le M$. If $s>0$, take $q-1$ shortest hub cycles followed by the one of length $M+1+s$. For $s=0,q=1$ take the shortest cycle. For $s=0,q\ge2$ take $q-2$ shortest cycles and one round trip on the two paths to a planted cycle, without traversing that cycle. Each walk contains an edge used exactly once, so repeating it gives **least** period $n$. This covers the delicate endpoint $2M+2$. The graph is strongly connected and the hub has two consecutive return lengths. Any sufficiently long path length between two vertices is obtained by inserting returns at the hub. Thus the matrix is primitive, and the shift is infinite by the unbounded least periods, as [required][mix].

## Why every coordinate can change independently

By the [quotient definition][group], exchanging two orbits of length $k$ contributes a half-turn at the missing periods $2k,4k,8k,\ldots$. For $m=4i+2$ there is exactly one possible source, $k=2i+1$. That pair is available, and it affects no other missing coordinate. The list of exchanges therefore acts by independent additions of $m/2$ at all $r$ missing positions.

* The identity has true invariants zero by [additivity before taking the quotient][add]. Every subset of those additions still represents zero. These are all the possibilities by the [exchange criterion][exchange]. This counts **reduced missing entries**, ignoring arbitrary extra list entries and multiples of each modulus.
* Each alternative is achievable by a program satisfying the full specification. Start with a valid program. On the single encoded input $(A,A,[I])$, print the selected list of length $4r$ with zeros at the other positions. Equality to one fixed finite input is decidable. [The representation][repr] fixes all level-zero generators, which [determine the map][ext]. Hence the change is correct for every promised interpretation of this input. Elsewhere leave the program unchanged. The choice of subset is fixed in each program.
* Each tuple is also the genuine invariant of an order automorphism. For each selected odd $k$, interchange its two planted cycles together with their respective connecting paths. The graph permutation $P$ commutes with $A$ and is an involution. The [step][step] with $R=P$, $S=P^{-1}A$ has $RS=SR=A$. Its regrouping is the vertex relabeling, since the first edge out of a vertex is forced by $P$ and the graph has no parallel edges. Right multiplication by $P$ preserves the row span of $I-tA$ since $P$ commutes with $A$. It therefore acts on the dimension module, permutes the positive generators and is its own inverse. The step [induces this map][induces]. At a missing period $m$ there is no gyration contribution. The [sign term][sgc] counts just the reversal of the two $m/2$ orbits when that pair is swapped. The step itself witnesses [the raw invariant][raw]. Distinct tuples thus distinguish distinct maps even though every one comes from a conjugacy.

For fixed $r$, a **single** class program can return the same all-zero list on all $2^r$ inputs represented by these permutations. Use the same finite exception argument for each matrix. Anyone given just the two graphs and that output would need at least $r$ more bits to distinguish all true tuples. This limitation disappears when the input map is available and the stronger computation below is used.

## Two coordinates always suffice to expose a conflict

The [earlier five-vertex example](../../v1-audit/181/Coupled.md) requires checking two periods together. That is the most that can be necessary to witness failure, regardless of the number of missing periods. This is independent of [finding 84’s matrix filter](../classes181/README.md).

Assume there are only finitely many missing periods, as [Theorem 3.1’s mixing hypotheses ensure][finite]. For each missing $m$, list all available exchanges at lengths $m/2,m/4,\ldots$, retaining only integral lengths with at least two orbits. Call the first entry $a(m)$, or zero for an empty list. Two nonempty lists with the same first entry are identical. An exchange changes a reduced entry by half its modulus. Thus an empty list demands equality, and every other coordinate must either stay put or move by half. Coordinates with a common first entry must make the same choice.

These tests suffice. Assign the desired change bit $b(a)$ at each observed first entry. Put zero at all other lengths, including zero. For each available $a$ let $p(a)$ be the next available length down the chain, or zero. Perform the exchange at $a$ precisely when $b(a)$ differs from $b(p(a))$. The bits cancel along each list, leaving exactly $b(a(m))$. Restrict these choices to the finite union of the lists, so only finitely many exchanges are performed.

Consequently two residue lists define the same class if and only if every pair of missing coordinates can be matched by one set of exchanges for that pair, including pairs with equal indices. A single coordinate detects an illegal move and two detect inconsistent choices. With $d$ distinct nonzero first entries the exchange subgroup has exactly $2^d$ elements. Hence

$$
|\mathrm{Ob}|=\frac{\prod_{m\text{ missing}}m}{2^d}.
$$

This also explains the cost of the [example program][code]. After computing raw residues it explicitly builds the reachable set. In the graph family above it reaches $2^r$ tuples even for the identity. The first-entry test avoids that enumeration. This observation does not bound the cost of computing the residues themselves.

## Following the proof before it discards information

The stronger output can be obtained by retaining intermediate equalities in the construction. It does not follow just by invoking the published existential specification.

1. [The search][search] finds a list of signed steps for a delayed matrix $R'$ representing the input map. [The list lemma][list] identifies its summed residue with $\mathrm{residue}(A,B,R')$ **coordinate by coordinate**. The proof uses only the resulting quotient equality. Its length bound includes every missing period.
2. The [conversion of the supplied polynomial matrix][delay] gives the map at some delay $a$. By the [invariant formula][formula] its value at period $j$ is $a\,\mathrm{residue}(A,A,A)_j-\mathrm{residue}(A,B,R')_j$.
3. For the step $(A,I)$ use the original edge label of $A$ in both numberings. The identity edge forces the intermediate vertex to be the target. Regrouping therefore reads the next edge, the shift by one. By the [step sign convention][sign] and [shift formula][shift], $\mathrm{residue}(A,A,A)_j=-o_j$ modulo $j$. This is zero at a missing period.
4. The [final list operation][negate] multiplies the printed natural at position $j$ by $j-1$. At every missing $j$ this gives the true invariant modulo $j$, since the delay term vanished. Naturals in the list need not be the least nonnegative representatives.

This is a written strengthening of the proof witnesses. No program was extracted from an existential proposition. The [finite decision check][check] still needs just the joint exchange test, so the distinction does not invalidate the decision result.

## Replay and scope

Run `sh replay.sh /absolute/path/to/crypto-notes` in this directory with Lean 4.34.1 and Python 3.10 or newer.

* [Pairs.lean](Pairs.lean) checks the two-coordinate criterion for lists following a common predecessor rule. It proves the simultaneous choice by taking successive differences of bits.
* [Independent.lean](Independent.lean) checks the unique exchange source for $4i+2$, one list of exchanges realizing each pattern, the printed list bounds and injectivity, and simultaneous disagreement at every missing position.
* [Lift.lean](Lift.lean) checks the final natural-number computation given the coordinate equality and vanishing shift term. The runner compares the list operation to the original definition.
* [check.py](check.py) counts primitive orbits by sparse traces, verifies the graph automorphisms and runs the pinned step and class routines on every subset for $r=1,2$. It compares the first-entry rule to the upstream half-turn formula for all 59,049 count profiles through period ten, using counts 0, 1 or at least 2.

The runner compares [20 axiom reports](expected.log) and the [finite results](check.log). The Lean files use Std. Graph realizations, identification with the upstream quotient, the proof about the chosen delay and the computability argument are written deductions. This check does not rebuild the upstream symbolic dynamics development.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/missing.tex#L23-L31
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Statements.lean#L69-L97
[decision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Statements.lean#L14-L22
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Main.lean#L46-L50
[mix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Definitions.lean#L44-L59
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Definitions.lean#L125-L140
[exchange]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/ObstructionGroup.lean#L24-L49
[repr]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Definitions.lean#L87-L105
[ext]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/DimensionModules.lean#L23-L45
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Invariants.lean#L47-L67
[induces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/NamedClass/StepNumbers.lean#L319-L328
[sgc]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Invariants.lean#L31-L43
[raw]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Invariants.lean#L71-L86
[add]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/NamedClass.lean#L99-L105
[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/code/obstruction.py#L66-L77
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm/ComputingClasses.lean#L28-L55
[list]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm/ListsOfSteps.lean#L84-L94
[delay]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Criterion.lean#L53-L77
[formula]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/NamedClass.lean#L60-L74
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/NamedClass/StepNumbers.lean#L330-L334
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/NamedClass.lean#L133-L150
[negate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/NamedClass.lean#L107-L126
[check]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm/NonzeroClass.lean#L14-L67
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Statements.lean#L57-L63
