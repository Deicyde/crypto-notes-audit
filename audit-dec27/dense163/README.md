# Note 163 · Equal numbers of clauses and variables

**The SAT lower bound survives a stricter input convention.** Consider the paper’s deterministic RAM, with time and space measured in terms of the length of the text in bits. Use the [upstream DIMACS printer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L67-L80) and require all of the following.

* There are exactly as many clauses as declared variables.
* Every name from 1 through the declared maximum occurs at least twice.
* Each clause uses three distinct variables and no signed clause is repeated, even after reordering its literals.

For every $c<c^*$ from [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/intro.tex#L13-L17), some $\varepsilon>0$ still rules out time $n^c$ together with space $n^\varepsilon$ on these formulas. At **three** occurrences per variable the same promises force every formula to be satisfiable. The distinction between two and three is exact.

This is an audit corollary. The [numbered theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Statements.lean#L11-L20) does not require these extra conventions. We found no defect in it. The deduction uses a new reduction described below. [The Lean checks](DenseCore.lean) cover the Boolean semantics and counts. Local access and the application to the time bound are mathematical arguments.

## Why the existing reduction does not settle this directly

The [formal three-literal restriction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L34-L60) bounds the largest printed variable number by the number of clauses. Gaps and repetitions are allowed. The [upstream block](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings/DistinctVariables.lean#L10-L28) uses $m=2^\lambda$ and an [offset $A>6m+1$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings.lean#L83-L101). With one-based printed names the lowest possible name is $A+1$. It prints $19A$ clauses and declares $A+6m+1$ variables by the [exact counts](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings/DistinctVariables.lean#L69-L84). Blocks 0 and $m$ coincide because the source indices are reduced modulo $m$. [NativeShape.lean](NativeShape.lean) checks these obstructions on the actual upstream construction. Its formula-level `alternate` answer rule agrees with satisfiability on every formula using all its names and disagrees on **every** output of this construction in the stated range. This is a test of which answers the promise determines. It makes no assertion about running time.

The [paper’s definition of a promise problem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L18-L22) requires disjoint answers. The general Lean format family also admits [ambiguous texts](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Sanity.lean#L73-L79). This comparison uses unambiguous DIMACS throughout. The [fixed-width source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L82-L97) also admits $\lambda=0$, unlike the [paper’s source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L32-L43). Those inputs have length three for one formula and six for a pair. Both [solving](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L17-L25) and [reducing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Classes.lean#L10-L24) only require eventual correctness, so raising the length threshold to seven removes this difference.

## A formula with no unused names

Start with a fixed-width formula with $m$ clauses on $m$ possible variables. Use printed decimal names. Let $N=10^j-1$ be the least such number at least $56m+4$. Reserve names $1,\ldots,N$ for extra clauses. The remaining $7m+1$ names have $w=j+1$ digits.

For each source variable $i$ starting at zero, sign $g\in\{0,1\}$ and clause position $p\in\{0,1,2\}$, use the copy numbered $N+1+6i+3g+p$. As in [Appendix B.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L21-L29), use a shared variable H, numbered $N+6m+1$. For every negative copy U and positive copy V of the same variable include

$$
(\neg U\lor\neg V\lor H),\qquad(\neg U\lor\neg V\lor\neg H).
$$

These 18 clauses per variable forbid the two signs from both having a true copy. For clause $i$, let A, B, C denote the positive variables corresponding to its three signed occurrences. Give the clause its own variable $z_i=H+1+i$ in the numbering. Print

$$
(A\lor B\lor z_i),\quad(\neg z_i\lor C\lor H),\quad(\neg z_i\lor C\lor\neg H).
$$

Together these allow a choice of $z_i$ precisely when $A\lor B\lor C$ holds. One can set $z_i=C$. In one direction copy each literal’s value into its three positions. In the other direction set a source variable true exactly when some positive copy is true. The consistency clauses make every true copy point to a true literal. This works for either value of H, including when the input repeats a literal or an entire clause. [Lean proof](DenseCore.lean#L16-L86).

Use the first $4g$ low names in $g=14m-1$ groups of four. For each group $(a,b,c,d)$ take the three positive clauses $abc,abd,acd$. On the remaining $R=N-4g\ge8$ low names take all cyclic windows of three consecutive names, again all positive. Setting all low variables true satisfies these clauses. The final count is

$$
21m+3g+R=N+7m+1.
$$

All low names occur twice or three times. Each copy occurs at least six times, H occurs $20m$ times, and each private variable occurs three times. The private variables distinguish even identical source clauses. Each consistency pair has its own two copy names and its two members differ in the sign of H. The extra clauses use disjoint groups or distinct windows of the cycle. Thus no signed clauses repeat. Exactly $10m$ unsigned variable triples occur twice, so a restriction on repeated **unsigned** triples would need a separate argument.

## Can a RAM obtain any bit quickly?

This is required for the reduction. Merely printing the new formula in polynomial time would be insufficient.

Use one block per source index, printing its three clauses and then its 18 consistency clauses. The DIMACS header takes $2w+8$ bytes. Each block takes $63w+153$ bytes, including exactly 48 minus signs. The blocks have constant length for a given input length, so a requested byte selects its block by division. Its three source literals can be read in $O(\lambda+1)$ steps. The rest of the block depends only on the index. The [count check](DenseCore.lean#L88-L104) uses the printer’s spaces, terminating zero and newline.

For the low names let $D(a,b,t)$ be the sum of the decimal digit counts of $a+bi$ for $0\le i<t$. Start at $t$ and add the number of these names at least $10^r$ for each positive $r$ up to $j$. Each addition needs only a threshold comparison and integer arithmetic. The first $u$ groups of four occupy

$$
15u+2D(1,1,4u)+D(1,4,u)
$$

bytes. For the cycle let $P(t)$ be the digit sum of the first $t$ entries of the cyclically repeated list of remaining names. Whole cycles and the last partial cycle are two calls to $D$ with stride 1. The first $u$ windows occupy $5u+\sum_{r=0}^2(P(u+r)-P(r))$ bytes. Binary search on these increasing prefix lengths locates any requested group or window. Then read the desired character and bit directly.

The input length $3(\lambda+1)2^\lambda$ determines $\lambda$ by a short loop. The output has $\Theta(m(\lambda+1))$ bits. Since $N=O(m)$, all offsets and intermediate values need $O(\lambda+1)$ bits. A length or bit query uses $O((\lambda+1)^2)$ RAM steps and polynomial space in $\lambda+1$. The same two programs work at all lengths, computing the layout from the input length and the fixed arithmetic rules. The map can take arbitrary values outside the source promise. These operations use [the original machine instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L30-L92). The [other-problems result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Statements.lean#L39-L42), [proved here](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Main.lean#L85-L94), now applies with fixed-width SAT as the source. For a pair promised to have exactly one satisfiable member, apply the construction to both sides. The split is known from the length.

## Why three occurrences would be too many

With $v$ clauses there are $3v$ literal positions. If there are $v$ declared variables, all occurring at least three times, each occurs exactly three times. Any collection of $r$ clauses uses at least $r$ variables, since fewer variables could not supply its $3r$ positions. Hall’s marriage theorem gives a different variable for each clause. Set that variable to satisfy its chosen occurrence. These choices never conflict. [Hall.lean](Hall.lean) proves the matching exists, even when a clause repeats a variable. [The assignment lemma](DenseCore.lean#L105-L117) then proves satisfiability.

### What fails at three in the actual RAM theorem?

[Threshold.lean](Threshold.lean) writes the rows as lists of literals using the original formula type. It adds the occurrence condition to the [single and paired inputs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L47-L58). In `regular`, both the rows and the names are indexed by the same finite set of size $n$. Each name has three distinct positions. Thus all names occur and the largest printed name is $n$ for nonempty inputs. The empty formula has both counts zero. Conversely, rows on these names with the required counts can be indexed this way by listing their three positions.

Every promised single input has answer yes. The pair requires exactly one satisfiable member, so **the paired promise is empty**. Both conclusions hold if one further forbids repeated signed clauses, which these checks allow. The [original RAM](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L93-L111) starting at the instruction `halt true` meets [both bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L17-L25) at time and space zero, for every choice of exponents. This holds for every format, including a format with ambiguous strings, because the restricted relations have no negative answers.

There is also no alternative [local reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Classes.lean#L16-L24) from the corresponding [fixed-width input](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L85-L97) at this threshold. [NoMap.lean](NoMap.lean) constructs arbitrarily long negative instances of each source problem. In the first formula two clauses force opposite values of the same variable. For the pair, the second formula forces only one value. For any proposed cutoff there is such an instance above it. Its answer cannot be preserved, regardless of the time allowed to compute the map. This rules out one answer-preserving output per input. It does not address reductions making arbitrary oracle calls.

## Reproduction

Run `sh audit-dec27/dense163/replay.sh` from the audit root with Lean 4.34.1 through elan and Python 3.10 or newer. The [nine reports](expected.log) come from an independent Std proof. [The validator](layout.py) compares a full printer with a reader that computes positions from the fixed-width source. It checks all 4,104 ordered formulas for $m=1,2$ after eliminating private variables and checking the gadgets separately. Across five layouts it compares all 222,081 output bytes and 1,776,648 bit requests on paired inputs. The shortest pair is outside the promise and tests layout only. [Recorded results](layout.log).

The two further checks import the original modules. From the pinned upstream checkout, with `AUDIT` set to this audit checkout’s absolute path, run

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build SatTimeSpace.Definitions.Classes SatTimeSpace.Definitions.Formulas SatTimeSpace.Encodings.DistinctVariables
lake env sh "$AUDIT/audit-dec27/dense163/native.sh" "$SOURCE"
lake env sh "$AUDIT/audit-dec27/dense163/shape.sh" "$SOURCE"
```

The [22 reports](native.log) include the first nine again and 13 more for the matching, the restricted problems, the program and the impossibility of a local reduction. [Five further reports](shape.log) concern the original construction. The RAM program checked here is the constant solver at three occurrences. The two-occurrence reduction, its RAM implementation costs and the resulting lower bound remain written proofs. The tests do not certify a DIMACS parser.
