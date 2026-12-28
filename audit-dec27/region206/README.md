# Note 206 · How many messages must a decoder handle?

**Recovery on a set of positive volume already gives the full length bound.** The set may be different for each requested symbol and each pattern of overwritten positions. Even the decoder, the replacement values and the positive success guarantee may change with that pair. In contrast, one common **dense** set of messages containing every possible value at every coordinate can be too small. We give a linear-length example.

Neither side is a counterexample to [Theorem 1.2][paper]. Both the paper and [Lean][definition] require one positive success probability for the whole code. We checked whether the passage to the length bound relies on being able to integrate the decoder over a continuum of messages. It does not. This sharpens the [earlier comparison](../../v1-audit/206/README.md) of pointwise success with a uniform guarantee.

The [exact pointwise criterion](../card206/README.md) treats arbitrary success levels with no joint measurability assumption. It gives the precise condition for the length conclusion to survive this change.

## An equivalent test of the code

Let $C$ be a linear map from $k$ real or complex symbols to $n$ symbols. Fix a requested coordinate $j$ and a set $Z$ of at most $\rho n$ positions. Allow the following four choices to depend on $j,Z$.

* A randomized decoder using at most $q$ queries on each run.
* Fixed replacement values for the entries in $Z$.
* A measurable set $S$ of messages of positive Lebesgue measure, however small.
* A number $\varepsilon>0$.

For every message $x$ in $S$, overwrite the specified entries of $C(x)$ and require success probability at least $\varepsilon$ on this one received word. We use the exact [success criterion][event], a measurable set of coins witnessing this probability. There is no requirement of joint measurability in the message and coins.

**Claim.** Passing this test for every $j,Z$ is equivalent to the original definition. The reverse construction can change the decoder. In particular we recover a single positive guarantee for **all** messages and all adversarial errors, even though the tests give one overwriting per pattern and a separate set of messages.

One direction uses the original decoder on the entire space with zero overwrites. For the other, fix one passing test. We show that some set of at most $q$ surviving rows spans the desired coordinate. The upstream [equivalence][converse] then gives the original decoder guarantee. Its converse direction simply draws a set of rows before seeing the received word. Some such set avoids all errors and can recover the symbol by a linear combination.

## Why a small region is enough

Suppose no such set of rows exists. Let $\mathcal Q$ consist of all subsets of at most $q$ surviving positions, including the empty set. For each $\sigma\in\mathcal Q$ use [linear separation][hidden] to find $m_\sigma$ with requested symbol one and with $C(m_\sigma)$ zero on $\sigma$. Fix an integer $t>|\mathcal Q|/\varepsilon$. The proof of [Lemma 4.3][matching] uses independent random offsets in these directions. Its original finite set of messages could miss $S$ entirely.

Instead, inside $S$ we can place an array of the form

$$
x_0+\sum_{\sigma\in\mathcal Q} a_{\sigma,i_\sigma}m_\sigma,
\qquad i_\sigma\in\{1,\ldots,t\},
$$

where each individual list of real offsets contains $t$ distinct numbers. Different lists can have different spacings. The messages in the whole array need not be distinct.

1. For any measurable region $B$ of positive measure and one direction $m$, two distinct translates $B-u m$ and $B-w m$, with $u<w$, overlap in positive measure. Otherwise we would have uncountably many pairwise almost disjoint sets of positive measure in a sigma-finite space.
2. Suppose a finite nonempty list of offsets works for every starting point in $B$. On that intersection we can use every old offset plus $u$, and also the largest old offset plus $w$. The last offset is strictly larger than all the others. Starting with zero, this gives any finite number of choices while keeping a positive-measure region of base points.
3. Repeat inside the last region for the next direction. A final base point works for every combination of choices.

Draw the indices independently and uniformly. For a fixed coin tape and fixed indices other than $i_\sigma$, all replies on $\sigma\cup Z$ stay the same as $i_\sigma$ varies. If a run stays there, the same adaptive path and output are forced throughout this variation. The correct output takes $t$ distinct values. Thus the chance of staying there and being right is at most $1/t$. Taking the union over $\sigma$ gives success below $\varepsilon$ on average for each fixed tape.

The [pinned averaging lemma][average] now contradicts the lower bound. It integrates only the finitely many measurable success certificates, never the whole message-dependent rule. This is the same finite argument used in the [source proof][grid]. The original [matchings and length argument][length] applies with precisely its original constant $c_q$, and the [eventual bound][eventual] still excludes polynomial length at fixed positive error fraction and fixed query count.

This also resolves a measurability question about varying success probabilities. Suppose each overwritten input succeeds with some positive probability on a positive-volume region. If the numerical success probability is measurable there, some level where it is at least $1/r$ has positive measure, by countable subadditivity. More generally it suffices that one such level contains a measurable subset of positive measure. Any pointwise decoder on a failing erasure pattern must have **inner measure zero at every positive success level**. This last statement makes no assumption that the levels themselves are measurable.

## A dense set on which one query works

For $k\ge16$ over the reals take $C$ to be the identity, $n=k$, $\rho=1/2$ and query budget two. Then $\rho k\ge4q$. Build a countable dense subset $D$ of $\mathbb Q^k$ such that projection onto each coordinate is a bijection from $D$ to $\mathbb Q$.

* Enumerate all open boxes with rational endpoints. In turn put one rational tuple in each, always choosing values unused so far in their respective coordinates.
* Interleave these steps with all requests to put a specified rational at a specified coordinate. Skip a request already met. Otherwise add the tuple using fresh rationals at the other coordinates.

At each stage only finitely many values are unavailable. Adjoin all constant tuples with irrational value. The resulting set is dense, Borel, of measure zero and has every coordinate projection bijective onto the entire real line. An entry and its position determine the whole message on this set. The inverse maps are Borel since away from the rationals they return the constant tuple.

A uniform random query therefore recovers any requested symbol with probability at least $1/2$, for **every** allowed corruption. This uses the same set of messages for every corruption and a single decoder per requested symbol. The length stays linear for arbitrarily large $k$. On the full space even unlimited queries cannot give a positive uniform guarantee, since erasing the requested coordinate hides it entirely. This agrees with the upstream [identity test][identity].

## Replay and limits

[Region.lean](Region.lean) proves the overlap and finite array lemmas. [Transfer.lean](Transfer.lean) imports the pinned decoder proof. It checks both directions of the equivalence, the real and complex specializations, the transfer of the exact length statement and the one-query calculation given a reconstruction function for each coordinate. It also rechecks failure of the identity code on unrestricted inputs. The construction of the dense set and the measurable-level argument are written proofs.

The length calculation takes the named [LengthBound][statement] as a premise. The [upstream theorem][main] supplies it. This replay builds the decoder dependencies and does not rebuild the geometric length proof.

With Lean 4.34.1 and absolute paths to the two checkouts run

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build RealLDC.Codes.Decoders
lake env sh "$AUDIT/audit-dec27/region206/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/region206/verified.log" fresh.log
~~~

The [runner](replay.sh) rejects placeholders and treats warnings as errors. Compare the [12 reports](expected.log) with the [fresh replay](verified.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/intro.tex#L11-L27
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Definitions.lean#L20-L49
[event]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Definitions.lean#L35-L40
[converse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L149-L175
[hidden]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L41-L47
[matching]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/tex/codes.tex#L30-L40
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L63-L78
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L95-L122
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L133-L151
[eventual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Length.lean#L191-L198
[identity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Sanity.lean#L105-L112
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Statements.lean#L14-L35
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Main.lean#L12-L18
