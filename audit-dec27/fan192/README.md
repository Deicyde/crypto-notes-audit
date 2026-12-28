# Note 192 · How much length sharing does the reduction need?

**Three names per group suffice.** Theorems 1.1 and 1.2 survive a simultaneous restriction. Use a single binary word equation, put every variable exactly once on each side, and allow only explicit length equalities on disjoint triples. Within each triple there are just two equalities. Isolated names are allowed. The possible tuples of the original words are preserved through this change. In the [fixed construction with two varying runs][runs], both runs can still be the only varying data.

**Pairs alone fail for this particular translation.** Suppose a compiler keeps the old equation intact, appends a strictly regular equation on fresh names and must preserve the possible lengths of the original variables. Even the input $UVW=UVW$ with $|U|=|V|=|W|$ rules out disjoint pairs. [The pumping proof](Pump.md) handles every possible appended equation, including an empty one. This leaves open what a compiler that rewrites the original equation could achieve.

## What the paper and Lean require

The [paper][paper] and the [numbered statements][statements] allow arbitrary affine length constraints. Theorem 1.2 promises precisely the natural-number zeros of the given polynomial as the projected lengths, in both directions. A transformation that preserved only whether *some* solution exists would fall short. The [actual proof][proof] already gives strict regularity before it weakens its conclusion to regularity. The [first-length construction][first] retains the stronger guarantee.

There is a separate [result on systems][systems]. Its [conversion][conversion] even produces disjoint pairs of names, $3k+1$ and $3k+2$ for constraint $k$. It also adds two equations per constraint and can repeat an old variable. Applying that conversion alone would lose the single-equation guarantee. Neither the paper nor the Lean proof makes that inference. **We found no error in the numbered claims.**

## Replacing one length group

First use [the two-marker transformation][earlier] to replace affine constraints by pairwise equalities while keeping one strictly regular equation. In brief, write each constraint as $A=B$ with nonnegative coefficients and constants. Represent $A$ twice by fresh patterns $P,Q$ and $B$ twice by $R,S$. A term $c|U|$ contributes $c$ distinct fresh names per pattern, each tied in length to $U$. Literal powers encode the constants. Append

$$
P a R S b Q = S a Q P b R.
$$

Both halves have length $A+B+1$. If $A<B$, the comparisons require a single position in $S$ to be both $a$ and $b$. If $B<A$, the same happens in $P$. When the lengths match, filling the fresh words entirely with $a$ works. This step can create large groups of equal lengths.

Take connected components of the resulting undirected equality graph, discard the old edges and skip singletons. For a component with distinct names $U_0,\ldots,U_{t-1}$ do the following.

1. For each $i$ introduce fresh $X_i,Y_i$. The entire list of new side constraints for that member is $|X_i|=|U_i|$ and $|U_i|=|Y_i|$.
2. Use the marker $W_i=00\,1^{i+1}\,01$, where 0 and 1 denote the two letters.
3. Append the following blocks on their respective sides, in order from $i=0$ through $t-1$, with $j=i+1$ modulo $t$.

$$
X_i W_i Y_j = X_j W_i Y_i.
$$

For example, three old names give one appended equation

$$
X_0 W_0 Y_1\ X_1 W_1 Y_2\ X_2 W_2 Y_0 =
X_1 W_0 Y_0\ X_2 W_1 Y_1\ X_0 W_2 Y_2 .
$$

Each fresh name occurs exactly once on each side. The three-name bound concerns **explicit** equalities. The equation itself will force many more lengths to agree. Each block has length $|U_i|+|W_i|+|U_j|$ on both sides under the new constraints alone. Splitting off blocks from the right therefore recovers the old word equation and all the block equations. This argument never assumes that different old names have equal lengths.

### Why unequal lengths cannot get around the cycle

The markers start with 00, contain no other 00, and end in 1. No marker can begin strictly inside another, even if it would extend into an arbitrary following word. Two different markers cannot start at the same position either. At the first position after the shorter run of ones, they disagree.

Take a shortest $X_i$ of length $m$. If the lengths differ, choose the last shortest one before a longer neighbor, going around the cycle. Compare the two sides of its block at position $m$, counting from zero. On the left $W_i$ begins there. On the right the displayed marker begins strictly later. It cannot overlap this occurrence, so the whole of $W_i$ sits inside $X_{i+1}$ starting at $m$.

Now suppose $W_i$ has reached $X_k$ at position $m$. In the block for $k$, the opposite marker $W_k$ starts no earlier than $m$. Before returning to $i$ the markers are different, so equal start positions are impossible. Overlap is also impossible. Thus the same copy of $W_i$ must fit inside $X_{k+1}$. Eventually it would have to fit in $X_i$ starting at its end. This proves that all lengths agree, even when several indices share the minimum or $m=0$.

Conversely, when the lengths agree assign every fresh word the same string of zeros of that length. All old word contents stay untouched. Components use disjoint names, so iterating the construction preserves the entire projection. For larger alphabets the same argument applies by mapping all letters to bits while fixing the two markers' letters. This mapping is needed only to show necessity. The binary witnesses already work for sufficiency.

## Consequences and scope

* For Theorem 1.2, take the strictly regular output of the source reduction. The two translations above are computable on finite lists and preserve every designated word. This yields exactly the required lengths, even with the stronger syntax. For Theorem 1.1, a solver on this narrower promise would therefore decide solvability of polynomial equations over the natural numbers.
* For [the two-run family][runs], first include the extra equality between the new suffix variable and the original first variable. Replace all equality components together. Their membership and the new blocks are independent of the input. Only the original two literal powers still vary.
* In the appended-equation approach, [disjoint pairs](Pump.md) cannot reproduce a triple. With every other word fixed, a variable appearing once per side can grow by repeatedly adding a suitable prefix. The only length that would have to follow it is its partner's. In the tautological example at least one of the other two old lengths can be left fixed.
* One group of $t$ names adds $2t$ variables, $2t$ equalities and $t(t-1)/2+5t$ literal letters per side. This count is for the cycle step. The preliminary expansion of binary affine coefficients into repeated copies need not be small. No bound on the size of the source reduction is inferred here.

## Reproduction and limits

From this directory in the audit checkout, with elan, Lean 4.34.1, Python 3 and the [pinned source][source] available, run

~~~sh
sh replay.sh /absolute/path/to/crypto-notes > fresh.log
diff -u verified.log fresh.log
~~~

The [runner](replay.sh) uses a fresh directory, rejects proof placeholders, compares the copied source fragments, treats warnings as errors and compares all [78 Lean reports](expected.log) and both sets of finite results with [the replay](verified.log).

| Checked in Lean | Files |
|---|---|
| Nonoverlap, propagation, splitting a finite cycle and lifting exact lengths | [Mark](Mark.lean) and [Cycle](Cycle.lean) |
| The actual word syntax, strict regularity, substitution and an extension retaining every old word below the fresh cutoff | [Layout](Layout.lean) and [Projection](Projection.lean) |
| Appending to an arbitrary earlier equation with prior side constraints, and the size of every new component | [Append](Append.lean) and [Triple](Triple.lean) |
| The obstruction for disjoint pairs, using [source definitions][defs] copied and checked against the pin | [Pump](Pump.lean) and [scope](Pump.md) |
| Five reports replayed from both earlier word tests | [Split](../../note-192/Split.lean) and [Runs](../../note-192/Runs.lean) |

[check.py](check.py) builds the full equation and decides feasibility at fixed lengths by identifying symbols at equal positions. It never splits the concatenation into blocks. The [48,483 comparisons](check.log) include empty words, large gaps, nonmonotone lengths, sparse names, repeated constraints and the two varying runs. [pump.py](pump.py) checks the copied definitions and [separate finite examples](finite-pump.log).

The integration over all components, computability, the extension to larger alphabets and the transfer from the paper's polynomial and undecidability results are written arguments. The new proofs import Std and the checked excerpts. We did not rebuild the source's full undecidability development for this check.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L9-L28
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L21-L42
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L19-L24
[first]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L31-L40
[systems]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L55-L58
[conversion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/EqualLengths.lean#L35-L49
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L10-L93
[runs]: ../../note-192/TwoRuns.md
[earlier]: ../../note-192/Equalities.md
[source]: https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9
