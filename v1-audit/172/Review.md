# Note 172 · When does Theorem 1.1 have a refutation to bound?

**At the gate budget used in Theorem 1.1, the one-way lift in finding 12 cannot turn an unsatisfiable circuit formula into a satisfiable replacement. There is a different reason why much of Theorem 1.1’s size range has no refutations.** Write $N=2^n$ for the number of rows in the truth table. For $n\ge64$ we obtain these bounds for the [actual formula][formula].

| Number of gates | What happens |
| --- | --- |
| $1\le s\le \lfloor N/n\rfloor$ | At least a fraction $1-2^{-N/(2n)}$ of all tables give unsatisfiable formulas. |
| $U(n)\le s\le N$, with $U(n)=(1+o(1))N/n<2N/n$ defined below | Every table gives a satisfiable formula. There are [no refutations][sound] in a sound system. |

Thus **at least a fraction $1-2/n$ of the permitted integer sizes** in any nonempty interval of [Theorem 1.1][paper] have no refutations for any table. This counts sizes equally, a choice that gives great weight to the largest ones. It is not a probability over inputs. The result follows by discarding an initial segment from $1,\dots,N$ when imposing the theorem’s lower cutoff.

At fixed sufficient depth in a complete system with false, [the existence lemma][complete] supplies actual bounded-depth refutations for every unsatisfiable instance. For any such fixed positive depth, $s=\lfloor N/n\rfloor$ eventually exceeds the theorem’s polynomial lower cutoff. Almost every table at **that** size has a refutation, and the lower bound applies to each one. This sharpens the [previous nonvacuity check](README.md). No main conclusion fails.

## Why the switch cannot invalidate the main use

[Theorem 10.3(a)][equi] asks that the original and replacement circuits realize exactly the same tables. The [formal statement][lifting] guarantees inclusion in one direction. The [authors disclose the omission][disclosed]. A [direct wiring](../../audit-dec27/lifting172/README.md) can add tables, even with local consistency. The repair there proves equivalence conditional on correct delivery of the gate arguments. A complete formal derivation of that condition from the physical wiring is still separate.

For the main use fix $s>0$. The set of tables making the circuit formula satisfiable equals the **union** of the tables attained by all seeded circuits of size at most $s$.

* From right to left, for each circuit that fits, the [encoding lemma][enc] supplies a [projection][projection] sending any solution of its constraints to a satisfying assignment of the circuit formula. The [earlier Lean proof](../../audit-dec27/switching172/Fresh.lean#L124-L145) establishes this implication by contraposition for every encoding with that projection property.
* From left to right, [read a circuit description][read] from a satisfying assignment. Take that very circuit with no seeds and use its last gate as the output. The claimed gate values give a solution for every row.

The existential circuit cannot move outside the quantifier over tables. Even when every table has some circuit, a **single** [seeded circuit][seed] of size at most $N$ realizes at most a fraction $2^{-N/2}$ of the tables. Trace both arguments backwards from the output, stopping at seeds. With $r$ reached ordinary gates and $t$ reached seeds, the connected graph on these nodes has at most $2r$ edges. Hence $t\le r+1$ and $r+t\le N$. Since $N$ is even, $t\le N/2$. Acyclicity fixes the output table once those $t$ bits are set.

The [formal main theorem][spec] quantifies over the table after fixing the gate budget. The [generator][gen] selects a single replacement and discards the reduction back to its predecessor. The [main proof][main] checks the size before using the encoding projection for that replacement. Even an added table must therefore lie in the union above. The [superpolynomial corollary][cor] checks the size separately. The [algebraic argument][alg] uses a different circuit. None of these checks establishes the omitted reverse implication for an arbitrary lift.

## How many tables have a circuit?

Use ordered binary gates with the three [operations][ops] in Lean, including the ignored second input of NOT. Delete unreachable gates and repeat the output by AND with itself to reach exactly $s$ reachable gates. A bare input or constant can be copied the same way.

Starting at the output, traverse the arguments in order. Emit one marker for a new gate, recording its operation, then visit its two arguments. Otherwise emit a reference to an input, a constant or an already numbered gate. Number gates at first visit. The traversal contains $s$ new gates and $s+1$ references, and the record determines the function. Thus at most

$$
2^{2s+1}3^s(n+2+s)^{s+1}
$$

tables are possible. At $s=\lfloor N/n\rfloor$ and $n\ge64$, $n+2+s\le N/32$. The base-two logarithm of the count is at most $4s+1+(s+1)(n-5)=s(n-1)+n-4\le N-N/(2n)$. Divide by $2^N$. Smaller budgets can only reduce the set of tables.

## A circuit for every table

Here is a direct construction using shared disjunctions. Set

$$
k=\lceil 2\log_2 n\rceil,\quad M=2^k,\quad P=2^{n-k},\quad b=n-2k,\quad L=\lceil M/b\rceil .
$$

1. Split the input into a $k$-bit part and an $(n-k)$-bit part. Build the indicator of each possible value of each part. Negate individual inputs once. Extend prefix indicators by AND with the next bit or its negation, starting at true. This costs at most $n+2M+2P$ gates.
2. Divide the $M$ first-part indicators into $L$ blocks of at most $b$ indicators. For each block build all subset disjunctions from false by adding one indicator to each existing subset in turn. This costs at most $L2^b$ gates.
3. For each of the $P$ second-part values, the truth table selects one such disjunction per block. OR these, AND with the second-part indicator, then OR the $P$ results. This uses at most $P(L+1)$ gates.

The sum $U(n)=n+2M+2P+L2^b+P(L+1)$ is sufficient. Use $MP=N$, $2^b=P/M$, $n^2\le M<2n^2$ and $L\le M/b+1$. Then

$$
\frac{nU(n)}N\le \frac{n}{b}+\frac4n+\frac3{n^2}+\frac{5n^3}{2^n}<2 .
$$

Indeed $2k\le4\log_2 n+2\le13n/32$ at 64 and thereafter by the slope bound, so $n/b\le32/19$. Each other term decreases. The right side tends to one and $PL\ge N/b$, giving the advertised asymptotic estimate.

## Reproduction

The [additional Lean proof](Range.lean) checks both directions of the union claim on the original definitions for all positive gate budgets. It also gives a useful control. Satisfiability of the circuit formula is equivalent to satisfiability of **every** encoding with the specified projection property, because the circuit formula is itself one such encoding. The word **every** matters. As a check by hand, a formula with no clauses accepts every assignment. It satisfies [the projection condition][projection] for every table because there are no clauses to check. Take three-bit parity at a budget of one gate. A binary gate reads at most two input bits, so the actual circuit formula is unsatisfiable even though that empty formula is satisfiable. The main proof uses the actual formula.

From the pinned Note 17 project directory build **CircuitBounds.Seeded** using Lake and set AUDIT to the absolute path of this audit. With Lean 4.34.1 run the following and compare [the four reports](Range.log).

~~~sh
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true "$AUDIT/v1-audit/172/Range.lean"
~~~

This check reused previously built upstream modules. It does not formalize the asymptotic counts.

Run **python3 -B threshold.py** and compare [the transcript](threshold.log). The [script](threshold.py) builds and evaluates the circuits, compresses them using the traversal, decodes the records, then evaluates the decoded circuits. It exhausts all 256 three-bit functions and tests 160 more functions with fixed random seeds. These small tests use smaller block parameters. The actual integer bounds are checked separately for all lengths from 64 through 4096. The asymptotic arguments and correspondence with the source are by hand.

I also reran the [wire consistency check](../../audit-dec27/lifting172/edge.py) with **python3 -B**. The [stored output](../../audit-dec27/lifting172/expected-python.log) matched byte for byte. Correct wiring passed all 4 and 4,096 cases respectively. Splitting one use of the shared pad changed the target forms in every case. This checks sensitivity to the wiring assumption on two finite instances.

[formula]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Definitions.lean#L44-L85
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/intro.tex#L13-L19
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Checks.lean#L21-L31
[equi]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/lifting.tex#L40-L46
[lifting]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L83-L89
[disclosed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/README.md#L49-L50
[enc]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded.lean#L93-L103
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Basics/Projections.lean#L128-L145
[read]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Descriptions.lean#L117-L139
[seed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Seeded/Circuits.lean#L39-L76
[gen]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Lifting.lean#L113-L138
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Main.lean#L44-L64
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Main.lean#L70-L90
[alg]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Algebraic.lean#L71-L91
[ops]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Definitions.lean#L29-L40
[spec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Statements.lean#L14-L23
[sound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Basic.lean#L153-L169
