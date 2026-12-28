# Note 218 · Does the exact answer depend on saving the last variable?

**The exact minimum survives even if we remove the full counting argument from the build.** We proved [Lemma 2.1][lemma] another way in Lean and replayed [Theorem 1.1][main], including its formulations with affine subspaces and numbered equations. The result is still $\lceil n/2\rceil+1$ for every positive dimension. The two proofs share a deeper result from Note 214. This check isolates the later step where the proof has only one copy of a row to spare.

## What was at risk

For a group $J$ of equations write $N(J)$ for the coordinates they use. Let $k$ be the number of equations in the group. The [published argument][price] distinguishes two tests on all nonempty groups.

| Sufficient condition for missing a vertex | Where the proof gets it |
|---|---|
| At least $2k$ coordinates | [Duplicate every row][two], match to distinct coordinates, and use ordinary splitting. |
| At least $2k-1$ coordinates | [Choose a row common to all tight groups][one]. Duplicate all other rows and protect the chosen one. |

The first test alone gives a block using at most $2k-1$ coordinates in every cover. For $2r+1$ variables that count would allow $r+1$ equations. The answer is $r+2$. The [source proof of Lemma 2.1][source] directly invokes the second test through the [list criterion][lists].

Our [earlier check](../Review.md) doubled an essential cover to recover the minimum. It left open how to recover the exact **intermediate lemma** in Lean for arbitrary finite sets of equations, including redundant and constant rows, using the upstream definitions. The construction below does this without assuming an essential cover in either dimension.

## Why the first test suffices

[Join.lean](Join.lean) proves the following implication over any field. If the first test works in dimensions $n$ and $2n$, the second test works in dimension $n$. All restrictions to faces keep the original $n$ positions, with zeros in the frozen coordinates.

Suppose a cover passes the second test. Choose a smallest covering subfamily $C$. It still passes the test.

1. **Every proper subfamily passes the first test.** Otherwise some proper $D$ uses exactly $2|D|-1$ coordinates. Choose a vertex missed by $D$ and freeze those coordinates at its values. The other equations must cover that face. For any group $J$ of the other equations, apply the second test to $D\cup J$ and subtract $|N(D)|$. At least $2|J|$ fresh coordinates remain. If distinct rows coincide after freezing, lift a subset of the image to its original rows. The image has no more rows than its preimage. Thus the frozen cover contradicts the first test in dimension $n$.
2. **Merge one row across two copies.** Choose any equation $e$ in $C$. In two disjoint sets of variables $x,y$, keep the other equations on each side and replace the two copies of $e$ by $f_e(x)+f_e(y)=0$, where $f_e$ is its left side minus its right side. If all retained equations miss, both summands are zero. This gives a cover in dimension $2n$.
3. **Count every group in the new cover.** Without the merged row the two sides are proper subfamilies. They each have two coordinates per row and the coordinates are disjoint. With the merged row and $a,b$ other rows on the two sides, include $e$ in each projection. The second test gives at least $(2a+1)+(2b+1)=2(a+b+1)$ coordinates. Thus the new cover passes the first test, a contradiction. The Lean proof uses upper bounds on the number of distinct rows, so it needs no assumption that taking an image preserves cardinality.

[Sharp.lean](Sharp.lean) supplies both instances of the first test from the existing [two-copy proof][two] and [polynomial argument][poly]. It replaces the proof of exactly the lemma used by the [lower bound][lower]. The later steps continue to use the original lemma statement.

## What is shared

[Original.log](Original.log) reaches the list criterion and the common-row argument. [Revised.log](Revised.log) reaches ordinary splitting and the new construction. The second build omits the entire criterion module and the separate permanent application. [Trace.lean](Trace.lean) rejects a revised environment containing any of eight selected original declarations, then follows proof values in both project namespaces. All seven target statements and their printed definitions agree after normalizing the two display forms of finite cardinality, `C.card` and `#C`. Each run checks 39 declarations for axioms, with only propositional extensionality, classical choice and quotient soundness reported.

There is an important limit. The upstream proof of [ordinary splitting][ordinary] uses [refined splitting][deep] with unit multiplicities. Both traces reach the same underlying existence proof. The second build bypasses the selection and protection argument **for the tight groups of the counting criterion**. It gives no independent verification of the common algebraic foundation.

## Other tests of the hypotheses

* [Redundancy](Redundancy.md) concerns a separate lower bound requiring every vertex to be covered in every coordinate. [Penalty.lean](Penalty.lean) proves that redundancy costs at least one extra equation and that equality forces every row to use every coordinate. In dimensions four and six even full support cannot attain the bound. The paper claims only a lower bound in that setting.
* [Pairing](Pairing.md) verifies the construction at equality. Every row has the fewest possible vertices belonging to that row alone, even after the odd-dimensional restriction.
* [Small characteristics](Prime.md) separates a failure of the proof method in dimension seven from the first failure of the formula in dimension nine over fields of characteristic five. These fields are outside the lower bound's hypotheses.

No main claim failed. The finite enumerations and the general arguments in the three supplements are separate from the Lean checks except where identified explicitly.

## Replay

Use Lean 4.34.1, an absolute `LEAN_PATH` for the pinned Mathlib environment, Python 3.10 or later and a Git checkout containing the pinned revision. Run from this directory.

~~~sh
sh replay.sh /path/to/crypto-notes
~~~

[The collector](collect.py) reads the pinned Git objects and groups the 55 source files reachable from the main module in import order. The two versions share 38 source bodies. The second includes seven more whole bodies and selected parts of three files, together with the local proofs. [The replay](replay.sh) builds in a fresh directory and compares both Lean transcripts and five Python logs. Grouping changes module boundaries. This checks the selected proofs and their dependencies, without claiming a full Lake build of all projects.

[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/grow.tex#L3-L11
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/Main.lean#L20-L44
[price]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/two.tex#L17-L25
[two]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/WhyTwo/Twice.lean#L17-L41
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L43-L72
[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/CrowdedSet.lean#L17-L39
[lists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L115-L122
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/WhyTwo/Terms.lean#L30-L54
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/LowerBound.lean#L19-L35
[ordinary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Splitting.lean#L22-L71
[deep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Refined.lean#L99-L126
