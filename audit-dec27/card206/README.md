# Note 206 · How much work does one probability bound do?

**The paper and Lean agree on the quantifier that protects Theorem 1.2.** For each code there must be one positive lower bound on the decoder's success, however small. It has to hold for every message, requested position and allowed corrupted word. We tested what happens if the same decoder may instead succeed with a different positive probability on each input.

That single change can take the required code length from **faster than every polynomial to linear**. Whether it does so in the source's very general decision-tree model depends exactly on the size of the continuum. This sharpens the [one-query example](../../v1-audit/206/README.md) to arbitrary fixed query counts and gives an exact test for every finite-dimensional linear code over the reals or complex numbers. The original theorem survives this check.

## Which guarantee the proof uses

The [paper][paper] puts the choice of $\varepsilon>0$ before the inputs. The [Lean predicate][def] does the same. The [formal theorem][statement] uses that predicate, a query count $q\ge2$ and the size condition $4q\le\rho k$. It allows arbitrary exact branching on real or complex values. Success needs a measurable set of random choices of the stated mass on which the answer is correct. The entire tree-valued function of the coins need not be measurable.

In [Lemma 4.3][lemma] and the [Lean proof][grid], if no surviving query set spans a requested symbol, one constructs a finite array of messages. Every deterministic decision tree is correct on at most a fraction $M/t$ of them, where $M$ counts possible sets of surviving queries. Choosing $t>M/\varepsilon$ contradicts the average of the success guarantees. The array itself changes with $t$. If the minimum success probability on each array is allowed to shrink with it, that choice of $t$ is no longer justified. The [span equivalence][span] is the step that supplies disjoint sets to the [length proof][length].

The [earlier regional check](../region206/README.md) still recovers that span condition when a positive probability level holds on a measurable region of positive volume for every requested coordinate and erasure pattern. The boundary below exploits arbitrary functions of exact replies, with no regularity assumption on the success probability as a function of the message.

## Exact consequence of moving the quantifier

Fix a positive query count $q$ and allow half the stored positions to be changed. Write $\mathfrak c=|\mathbb R|=|\mathbb C|$. The cardinals $\aleph_0,\aleph_1,\ldots$ begin with the size of the natural numbers and pass at each step to the next larger cardinal. Their supremum is $\aleph_\omega$. We use classical choice throughout.

| Assumption | Consequence for the existence of decoders with positive success on each input |
| --- | --- |
| $\mathfrak c\ge\aleph_\omega$ | For each such linear code and any error budget, pointwise success is possible exactly when uniform success is possible. The uniform decoder may be different. When $q\ge 2$ and $4q\le\rho k$, the original length bound and its constant transfer. |
| $\mathfrak c\le\aleph_t$ for some finite $t$ | At every $k>q$ one can use length $2(t(k-1)+1)$. The code passes the weaker condition and fails the source's uniform requirement for the same $q$. For $q\ge2$ and $k\ge8q$ the numerical hypothesis of Theorem 1.2 also holds. |

Thus the [title conclusion][growth] for the modified definition at a fixed positive $q$ and half corruption holds **if and only if** $\mathfrak c\ge\aleph_\omega$. In the second case even an eventual quadratic lower bound fails. The length factor is fixed once the finite index $t$ is fixed. We do not assume that either cardinal alternative is the actual size of the continuum.

## How to check an individual code

For a requested coordinate $j$ and a possible erased set $Z$, consider all sets of at most $q$ surviving positions. A direction is a message with $j$th coordinate one. Say it hides a set if its codeword is zero on that set.

1. If some set has no direction hiding it, its rows already recover the symbol by a linear combination.
2. Otherwise let $h$ be the fewest directions needed to hide all the sets. Each set must be hidden by at least one of them. For this $j,Z$ the weaker criterion is exactly $\mathfrak c\le\aleph_{h-1}$.

All pairs $j,Z$ must pass. One decoder per coordinate then works for all messages and corruptions without being told $Z$. The [general argument](lists.md) assigns countable lists to linear observations. The [decoder connection and evaluation examples](evaluation.md) explain how to use such lists and why adaptivity cannot circumvent the bound.

In the necessity proof, for each combination of the $h$ directions at least one direction is invisible to the queries along a successful path. Holding the other coefficients fixed, the tapes that miss this direction form the same set throughout that line. A measurable envelope gives only countably many coefficients with positive successful mass there. A cardinal counting argument then gives the bound. For sufficiency, coefficients of the encoding matrix lie in a countable subfield. Expanding the replies in a vector-space basis over that subfield gives finite sets of basis indices. A single enlargement rule turns those sets into countable lists containing the required answer for at least one choice of positions. A geometric distribution on the natural numbers can try every set and list entry with positive mass. The construction need not be computable.

**Examples.** Store the values of a degree-below-$k$ polynomial at distinct nonzero points and ask for its coefficients. At length $2k$ and half corruption, with $1\le q<k$, the exact condition is $\mathfrak c\le\aleph_q$. At $k=17,n=64,q=2$ it is $\mathfrak c\le\aleph_5$. At $k=25,n=96,q=3$ it is $\mathfrak c\le\aleph_{13}$. Both latter examples meet $4q\le\rho k$. The [affine hyperplane construction](evaluation.md#an-exact-family-from-affine-hyperplanes) counts the exact number of directions needed. Its auxiliary finite field labels positions. The code still has real or complex symbols.

## Replay and limits

The [runner](replay.sh) uses the pinned repository at revision `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Lean 4.34.1 via Elan and Python 3.10 or later. It rebuilds the audit proofs in a fresh directory against the upstream decoder module, rejects placeholders and treats warnings as errors. The [42 Lean reports](expected.log) and [integer tests](finite.log) are compared with the [fresh run](verified.log).

~~~sh
SOURCE=/absolute/path/to/crypto-notes
AUDIT=/absolute/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build RealLDC.Codes.Decoders
lake env sh "$AUDIT/audit-dec27/card206/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/card206/verified.log" fresh.log
~~~

* [Grid](Grid.lean), [Events](Events.lean) and [Necessity](Necessity.lean) prove the cardinal obstruction for the original adaptive trees, including potentially nonmeasurable query paths.
* [Closure](Closure.lean), [Support](Support.lean) and [Coins](Coins.lean) construct countable lists over a countable subfield and a fixed randomized decoder.
* [Exact](Exact.lean) combines the tests for different erasures, proves the exact equivalence and transfers the named length statement.
* [Evaluation](Evaluation.lean), [Blocks](Blocks.lean) and [Design](Design.lean) relate polynomial evaluation to covering sets, show failure of uniform success, construct the linear-length witnesses and prove the growth equivalence.
* [Incidence](Incidence.lean), [Affine](Affine.lean) and [Optimal](Optimal.lean) prove the exact covering count using incidence bounds and repeated points of a finite affine space. [Design](Design.lean) applies it to the decoder criterion.
* [finite.py](finite.py) checks eight instances, including all 662,349 query sets of the indicated maximum sizes, the lower incidence counts at every level and all 147 block polynomials by integer evaluation.

The transfer of the asymptotic bounds takes the source's named length statements as inputs. The [source supplies them][main]. This replay does not rebuild the geometric proof of those bounds. The cardinal test and the constructed counterexamples to the *weaker* requirement implying uniform success are independent of those inputs. The arbitrary linear observation version in [the list argument](lists.md), the extension to all codes with every $k$ rows independent in [the discussion of half corruption](evaluation.md) and the arbitrary fixed error-fraction calculation are written arguments.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/intro.tex#L11-L27
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Definitions.lean#L20-L49
[span]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L149-L175
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/codes.tex#L30-L40
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L95-L122
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L133-L151
[growth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L191-L198
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Statements.lean#L14-L35
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Main.lean#L12-L18
