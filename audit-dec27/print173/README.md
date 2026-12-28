# Note 173 · A printer for the smaller family and proofs of all four separations

**Removing the two extra table positions at every step gives a single family that satisfies all four propositional separation theorems.** Lean checks the actual replacement program, including its running time. The program emits the variable list as well as the clauses. This closes the remaining construction question in [finding 93](../../v1-audit/173/README.md) and rules out a second possible source of repetitions suggested by [finding 34](../../finding-34/README.md).

The [earlier comparison](../trim173/README.md) showed that any two valid numbered lists for the respective families admit exactly the same proof costs. That left two practical questions. Can a printer generate the smaller family within the required time? Does either actual printer repeat clauses, even if repetitions are unnecessary? The answers are **yes** and **no**, respectively.

[Complete.lean](Complete.lean) proves `Print173.joint`. The result has no extra assumptions. A single Turing machine writes the smaller family and the four conclusions hold for the *same* printed formulas with the parameters below. [Seal.lean](Seal.lean) also proves the four [original Lean propositions][statements] directly from these witnesses. The original existential propositions alone would allow different families.

| Paper result | Witness from the replacement program | What the check retains |
|---|---|---|
| [Theorem 1.2][theorems] | `emit d k n` | One constant for every valid triple. Short proofs with bottom fan-in $k+1$, cost at least $2^n$ with fan-in $k$. |
| [Theorem 1.1][theorems] | `emit (d−1) n n` for the integer root chosen at budget $N$ | Both formula size measures fit $N$. The same formula admits a depth-$d$ proof of size at most $N^c$ and requires at least $2^{N^{\delta/d}}$ symbols one level down. |
| [Corollary 15.5][other] | `emit 0 k n` | A polynomial upper bound on symbols for Res$(k+1)$ and a $2^n$ lower bound on **lines** for Res$(k)$. |
| [Theorem 16.1][other] | `emit (d−1) 1 n` | One family fixed before the Frege system is chosen. For each complete system the same system-dependent constant controls the starting threshold, exponent and extra depth. |

## What the printer changes

In the [printed lift][tables], each chain has tables strictly between its two endpoints. The [formal loop][loop] also allocates inner-table color variables at positions zero and $q$. Its lookup already uses the real endpoint tables there. The extra variables are unused at that step, but each triggers a new chain in the next step.

[Core.lean](Core.lean) keeps the [original loop order and parameters][family]. At every lift it filters the variable words **before** renumbering. It deletes exactly the [word pattern][tags] consisting of the color tag, row, color index, inner-table tag, an endpoint index and the rest of the chain name. It leaves that step’s generator for clauses unchanged. At the next lift both loops see the reduced input. [Correct.lean](Correct.lean) checks every tag, both endpoints and all six clause constructors using the [original numbering rules][numbering]. In particular the test on raw words agrees with the mathematical subtype in [Trim.lean](../trim173/Trim.lean).

[The definition in the paper][parameters] starts with the ordering principle, makes $d$ preliminary lifts and then one final lift. The program is total. It uses $k'=\max(k,1)$ and $n'=\max(n,k,2)$, as in the [original implementation][runtime]. They equal $k,n$ for $2\le n$ and $1\le k\le n$. Every theorem below that mentions the unrestricted output uses these normalized parameters.

## Are the actual lists shortest possible?

Yes, counting literal occurrences among all representations under the [original naming convention][lists]. The definition says which variables and labeled clauses must occur and permits repetitions. It is insufficient by itself to count the rows of an output.

* [Helpers.lean](Helpers.lean) and [Base.lean](Base.lean) check the loops for the ordering principle and prove that [renumbering by first position][idx] preserves uniqueness.
* [UniqueVars.lean](UniqueVars.lean) and [UniqueClauses.lean](UniqueClauses.lean) check that the variable names and the clause labels in the nested loops are distinct, including both directions of the matching and its off-diagonal pairs. This holds before and after filtering.
* [Actual.lean](Actual.lean) proves that the length of each list is the cardinality of the corresponding type. Distinct labels alone would allow identical clause contents. The [separate injectivity proof](../trim173/Distinct.lean) rules this out for the lifted formulas with positive $k$.

Let $C_f,C_p$ count the clause identifiers of the formal and paper families. On the theorem range the two actual printers emit precisely $3C_f$ and $3C_p$ literals. **The original printer emits more literals exactly when $d>0$.** The difference is three times the [optimal deletion count](../trim173/Sharp.lean). For example, the [previous calculation](../trim173/counts.log) at $(d,k,n)=(1,1,2)$ gives 459,359,698,919,054,981,490,662,614,115,549,184 extra literal occurrences. This is a count from the proved formulas and the independent integer calculation. Neither astronomical list was materialized. Equal counts at $d=0$ do not require byte-for-byte equality of the chosen numbering.

## Two size conventions and a machine bound

Let $P$ be the [paper’s size][size], declared variables plus clause identifiers, for the smaller construction. Write $L$ for the actual literal count of its printed CNF. [Actual.lean](Actual.lean) checks

$$
3P \le 2L, \qquad L \le 3P.
$$

The first inequality uses the [injection of variables into clause identifiers](../trim173/Bounds.lean). The second uses the absence of repeated rows in the actual output. The whole listing has weight $P+1$ under the source definition.

[Weights.lean](Weights.lean) proves that every intermediate listing has weight at most $B^{192}$ for $B=(n')^{d+1}$, with $B\le L\le B^{386}$. [Time.lean](Time.lean) also controls the numerical names, labels and literals. It proves the [upstream polynomial-time property][poly] for the full listing and its CNF projection. In the source encoding the input length of the three parameters is at most $6L+5$. Hence one Turing machine can print the full listing in at most

$$
(21P+6)^t
$$

steps for an absolute exponent $t$, even off the theorem range using the normalized family. The exponent is existential. The proof gives no practical runtime guarantee.

## Why the numerical proof bounds still work

[Results.lean](Results.lean) uses the [original estimates and simulations][uses] that lead to the four existential conclusions. It applies the [LK upper estimate][upper] before the conversion to an input-size bound. The upper cost $n^{e(d+1)}$ is at most $P^e$ because $n^{d+1}\le P$. For the Frege witness, the [simulation][simulation] gives a bound of $(n^{ed}+1)^t$ at depth $d+t$. This fits $P^{(e+1)t}$ for that witness. The proof allows the original system-dependent threshold and depth overhead. The hard directions transfer in reverse with no increase in proof size. For resolution the transfer preserves line count as well as symbol count.

The check concerns the four native propositional statements and the specific change of construction. It leaves the source proof systems intact, including their conventions for lines and clause membership. The [separate comparison of sets and lists](../clauses173/README.md) discusses one such convention. This package makes no claim about how the bounded-arithmetic search problem is encoded.

## Replay

Use Lean 4.34.1, a complete checkout of this audit, and [the source pin][pin]. Set both variables to absolute paths. The first Python command in the Lake build only prints the required Shared modules.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
CHECK="$AUDIT/audit-dec27/print173"
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build $(python3 -I -B "$CHECK/bundle.py" "$SOURCE" --imports)
lake env sh "$CHECK/replay.sh" "$SOURCE"
~~~

[The runner](replay.sh) builds three fresh Lean units. [bundle.py](bundle.py) uses the [existing traversal](../../frege-depth/replay.py) to read the 38 modules reachable from `DepthHierarchy.Main` directly from the pinned Git objects. It hoists imports and puts each body in its own section. It disables linting only for this upstream bundle. [merge.py](merge.py) runs the [earlier comparison](../trim173/assemble.py) against the full bundle and requires all [101 previous reports](../trim173/expected.log) to match. [assemble.py](assemble.py) then combines the 12 new modules in dependency order. The runner rejects proof placeholders and warnings in the audit code. The [69 new reports](expected.log) from the individual files matched the [fresh combined replay](verified.log). The checked constants use only the usual Lean axioms.

[theorems]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/intro.tex#L11-L32
[other]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lower.tex#L78-L105
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/setup.tex#L3-L7
[uses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L20-L118
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/UpperBound.lean#L99-L107
[simulation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Simulation/Frege.lean#L174-L197
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lift.tex#L95-L110
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lift.tex#L11-L54
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L17-L53
[loop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering/Program.lean#L21-L82
[tags]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering/Correct.lean#L15-L41
[numbering]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering/Correct.lean#L131-L157
[lists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering/Listing.lean#L13-L38
[idx]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering/Listing.lean#L55-L82
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering.lean#L14-L37
[runtime]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering.lean#L86-L135
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L31
[pin]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
