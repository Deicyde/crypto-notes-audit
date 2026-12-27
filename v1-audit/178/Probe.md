# Note 178 · The first group test can already exceed the faster bound

**Finding 13 affects the unrestricted proof's recursion even if its [initial padding](Padding.md) were free.** On a family of polynomial-length inputs with just one isomorphism, an intermediate set in the construction for Theorem 1.1 has $n^{\Theta(\log n)}$ members. The very same inputs qualify for $n^{O(\log\log n)}$ time in Theorem 1.3. The discrepancy arises before a single recursive subproblem is solved.

The [paper][intro] describes one algorithm. The formal statements [for general inputs][general] and [for restricted inputs][restricted] allow two machines. Both existence claims survive. Below we count the objects required by the **specific proof recipe**, without claiming that every Turing machine realizing the output function must materialize them. In particular, Lean does not specify or time a unique executable. The [previous argument](README.md) for obtaining both bounds with one algorithm still applies.

## The inputs

Take $a\ge2$ integral, $t=2^a$, $k=at^2$, $n=\binom{k}{t}$. Use the action of $S_k$ on the $t$-subsets of $[k]$, identified with the $n$ points in order. A cycle of length $k$ and the transposition of its first two points generate the group, since conjugation gives the adjacent transpositions. Use their two induced permutations for the [input tables][input]. Give each point a different binary label in the first string and permute those labels by the induced cycle in the second. There is exactly one isomorphism. Even with [unary indices and explicit tables][encoding], these four tables take polynomial space in $n$. The group belongs to $\Gamma_k$ by the chain through $A_k$.

The action is faithful because distinct points of $[k]$ can be separated by a $t$-subset. It is transitive and primitive. To see the latter, fix a subset $A$. Its stabilizer contains every transposition internal to $A$ or to its complement. Any strictly larger subgroup also contains the stabilizer of a different subset $B$ of size $t$. If $B$ meets $A$, it contains a pair crossing the cut of $A$. If disjoint, its complement contains such a pair since $k>2t$. Thus the larger subgroup also contains a crossing transposition and is all of $S_k$. A proper nontrivial block containing $A$ would have an intermediate stabilizer.

## Why the first test is reached

1. The [general proof][main] starts on the [full window][full]. [Relabeling][rename] changes only the letters. [The initial chain][start] has one partition into singletons. The [first orbit][first] is the entire window, and the [chain rule][chain] calls its solver before inspecting its answer. [Trimming][trim] keeps the singleton partition because it has $n>1$ classes. Thus the [empty-chain shortcut][leaf] is unavailable.
2. The [node routine][node] calls [nextStep][choice] on that partition. Its block action is the original action up to renaming. Primitivity excludes any proper merger. The next test compares the group order with $B=D^{C\lfloor\log_2 n\rfloor}$. For Theorem 1.1 the [chosen parameter][parameter] is $D=n+2$, and [the proof constructs][constant] $C\ge31$. Theorem 1.3 uses the supplied $D=k$ and its own fixed constant.
3. [The order test][order] uses [a partial transversal][search] of the trivial subgroup. In plain language, it lists distinct group elements, providing a complete list whenever the returned count is at most $B$. Its count cannot exceed the group order. If $k!\le B$, it therefore contains **exactly** $k!$ elements by [the cardinality lemma][card]. This is an explicit finite set, [encoded as a sorted list][encoding], with [at least one tree node per entry][size]. A short list of generators is not its encoding.
4. Even replacing just the order test by a faster one would leave the same issue. On a positive test the proof chooses the kernel on the blocks, here trivial. [The branching step][branch] uses [descent][descent], which again calls for a [full transversal][fullset] and combines pieces indexed by its members.

## Comparing the bounds

Write $L=\lfloor\log_2 n\rfloor$. The product formula for the binomial coefficient gives $(k/t)^t\le n\le k^t$, so $at\le L\le 3at$. Using just the largest $k/2$ factorial factors for the lower bound gives

$$
\tfrac12 (at)^2 \le (k/2)\log_2(k/2)
\le \log_2(k!) \le k\log_2 k \le 3(at)^2 .
$$

Consequently $L^2/18\le\log_2(k!)\le3L^2$. The general cutoff always passes. In contrast, for every fixed $C$, the logarithm of the restricted cutoff is $CL\log_2 k=O(L\log L)$, eventually smaller than $L^2/18$. So the two tests eventually **take different branches**. At $a=12$ even $C=1340$ is too small for the restricted test to accept. The asymptotic argument covers arbitrarily large constants.

The [paper's Step 3][paper] asks whether this is a Cameron action with $k\ge8$ **before** descending. This example is precisely such an action with one coordinate. Any other Cameron description with base degree at least eight must also have one coordinate. Its product of alternating groups is a nontrivial perfect normal subgroup of $S_k$, hence equals the simple group $A_k$. So the paper goes to Step 5, consistent with [the faster analysis][faster]. The example rules out transferring that analysis to the unrestricted Lean recipe unchanged. It does not contradict Algorithm 11.6 or either main bound.

## Replay

[probe.py](probe.py) enumerates the action of $S_8$ on pairs as a separate small example, tests every possible identification with a fixed point for primitivity and obtains 40,320 representatives for a unique answer. For the growing family it checks the cutoffs by integer inequalities. A dash in [the log](probe.log) means the factorial was bounded without computing it. [Count.lean](Count.lean) checks the size implication against the pinned shared encoding given the two cardinality properties of the representative search. [Its log](Count.log) records the dependencies. The argument connecting the input to that search is by source inspection and written mathematics. We did not rebuild the full note.

~~~sh
python3 -B probe.py | diff -u probe.log -
# With the pinned shared library and Mathlib on LEAN_PATH
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Count.lean | diff -u Count.log -
~~~

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/intro.tex#L16-L42
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L17-L21
[restricted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L43-L51
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L34-L48
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L160-L183
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L28-L34
[full]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/InputOutput.lean#L48-L50
[rename]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L39-L47
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L131-L147
[first]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Strings/Division.lean#L16-L24
[chain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Strings/Division.lean#L96-L119
[trim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Partitions.lean#L83-L84
[leaf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L95-L108
[node]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/OneNode.lean#L266-L283
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Choice.lean#L62-L97
[parameter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Algorithms.lean#L73-L98
[constant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Tame.lean#L141-L154
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PermGroups/SmallIndex.lean#L30-L39
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PermGroups/SchreierSims.lean#L21-L48
[card]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PermGroups/Transversals.lean#L20-L41
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Calculus/Loop.lean#L16-L23
[branch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/OneNode.lean#L126-L142
[descent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Strings/Division.lean#L132-L161
[fullset]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PermGroups/SmallIndex.lean#L14-L20
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/luks.tex#L63-L74
[faster]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/degree.tex#L15-L35
