# Note 148 · How much can one shared choice of machine encode?

**Theorem 1.2 survives.** We checked the order of the choices in the proof against the actual oracle and circuit definitions. Picking a machine separately at each length would lose the conclusion. For the distribution in [the earlier probability check](../law148/Distribution.md), predicting all of the first $n$ answers together almost surely requires at least **$n-O(\log n)$ bits** to select a prediction from any one fixed family of the allowed kind. This still holds when all the predictions can inspect the same oracle. A logarithmic saving is possible.

The quantitative bound is an independent extension. The [paper][paper] and [Lean][main] ask for one oracle and one language in BQP relative to it which lies outside every prime’s hierarchy. Neither requires an advice bound.

## Which language and which machines?

Write $b_k$ for the YES bit of the pair of sign lists at width $k$. The [printed proof][printed] accepts just $1^k$ at a YES width. [The formal witness][tables] accepts every string of that length. [Weights.lean](Weights.lean) proves directly from the [source score][score] that YES is attainable at every width and NO exactly at widths $k\ge2$. At widths zero and one the absolute scores are $1$ and $1/\sqrt2$. Adding two coordinates can either preserve a score or give zero, depending on a sign choice.

[Witness.lean](Witness.lean) proves that a single promised oracle realizes a specified sequence of labels **if and only if $b_0=b_1=1$**. In particular the formal language strictly contains the printed language for every promised oracle. The one-bit string `0` always distinguishes them. On $1^k$ they agree, including at $k=0$. The proof uses [table_oracleOf][inverse], so the different tables really are realized by one language. The [upstream quantum computation][quantum] decides the length language. To obtain the unary version one can first reject strings containing a zero.

The [shallow circuit predicate][shallow] chooses a separate circuit for each input string, subject to common depth and size bounds. [Covers.lean](Covers.lean) checks three possible readings.

1. Every fixed language gives a shallow map that ignores the oracle. Its outputs are constants. Therefore no oracle and language defeat **all** shallow maps.
2. If allowed to fix the entire family after seeing the oracle, even one map suffices for any singleton class at that oracle. If allowed to select a fresh index per input, two fixed constant maps suffice for every language.
3. The actual [class predicate][class] fixes a countable family **before** the oracle. Given the oracle and language, one index must give the entire language. The [source diagonalization][diag] supplies the premise of `early` for the length language and any fixed prime. Replacing a candidate’s input by $1^{|x|}$ preserves the circuit budget by `same_budget`. Thus the same obstruction applies to the paper’s witness.

In the [application][application] the union over primes is taken before selecting the oracle. The [countable family][countable] consists of finite descriptions built from quantifiers and deciders. We found no missing uniformity assumption in this argument. The [earlier review](../law148/README.md) treats the exact quantifier lengths and padding. The [sparse-width test](../../v1-audit/148/Review.md) examines which oracle tables the construction must be able to change.

## A quantitative test of the same order of choices

A predictor family is fixed before the oracle. For each $n$, each advice string of at most $n$ bits and each $1\le j\le n$, it supplies a Boolean answer using a circuit in the sense of [HasOracleCircuit][shallow]. There is one prime $p$, one constant depth $h$, and a common polynomial exponent bound $P(n)$ for the whole family. The size is at most $2^{P(n)}$. Oracle questions are fixed wires as in the definition. This permits the source’s [compiled adaptive computations][adaptive]. There is no uniformity requirement on how the circuits for different $n$, strings or positions are selected.

After seeing the oracle choose one advice string of length $b$ for the entire vector. Test its answers against the labels at $1^1,\ldots,1^n$. This is a shared budget across lengths. In particular the resource bound uses $n$ even for predicting the first few labels. Ordinary separate advice of one bit at each length already suffices for both witnesses, as checked by `advice`.

For $0\le e\le n$ let $V(n,e)=\sum_{j=0}^e\binom nj$. With probability one, for all sufficiently large $n$, **every** choice making at most $e$ errors satisfies
$$
b\ \ge\ n-\log_2 V(n,e)-O(\log n).
$$
The statement is simultaneous in $e$ and $b$. The constant may depend on the family. One can intersect the events for any countable collection fixed in advance, including different primes across families. One cannot intersect over all nonuniform families. For each realized oracle there is a family hardwiring its labels.

### Testing the whole list

Use [the independent table law and conditioning estimates](../law148/Distribution.md#conditioning-and-circuit-budget). At $k\ge21$, choose a fair label and then sample from the source’s Forrelated distribution conditioned on YES, or uniform conditioned on NO, respectively. Below 21 fix promised tables. The probability discarded in the two conditionings together is at most $655000\,2^{-k}$.

Ignore the first $m$ labels, where $21\le m<n$, but keep **every oracle bit** available to all predictors. Test whether any advice string of length at most $b$ gets the remaining $r=n-m$ labels right up to $e$ errors. For fixed target labels, this test is a single circuit. Include one row per advice string and error mask of weight at most $e$. Each row compares all $r$ outputs to the target with that mask added modulo two. There are at most $2^{b+1}V(r,e)$ rows, including shorter advice strings.

Freeze every table except the one at $k>m$. For $J$ rows [Compare.lean](Compare.lean) proves a bound of
$$
J(r\,2^{P(n)}+1)+1
$$
gates and depth $h+2$ in the free table. It uses the [source substitution proof][slice], one AND of signed literals per row and one OR. All positions may depend on the free table, including the earlier ones. This is why estimating each predictor separately would be insufficient.

Choose an integer exponent $A=P(n)+3n+4$ after taking an integer polynomial majorant for $P$. The gate bound is at most $2^A$. In the [circuit inequality][adv] take $t=A+k+5$ and $D=((p-1)t)^{h+2}$. By [the definition of advantage][gap] and the conditioning estimate, every such test has absolute difference of YES and NO acceptance probabilities at most
$$
\delta_{n,k}=1600^2\Xi(D)2^{-k/2}+2^{-k-4}+655000\,2^{-k}.
$$
For some integer $a$ this is $O(n^a 2^{-k/2})$ uniformly for $k\le n$, by the [formula for $\Xi$][xi]. Importantly, the number of rows has been absorbed **inside the gate bound**.

### Replacing labels while keeping the tables

Replace each of the last $r$ target labels by a fresh fair bit independent of all tables. At a replacement step, freeze the other tables and the other supplied labels. For $i=0,1$, let $C_i$ be the list test with target bit $i$ at this coordinate, and put $g_i=\Pr_Y[C_i]-\Pr_B[C_i]$ under the two conditional table laws. The success probability before replacement minus that after replacement is exactly
$$
\frac{g_1-g_0}{4}.
$$
Indeed the real pair uses the two matching combinations of law and label with weight $1/2$ each, and the independent pair uses all four combinations with weight $1/4$ each. This changes success by at most $\delta_{n,k}/2$. [Hybrid.lean](Hybrid.lean) proves this identity and accumulates the one-sided error for an arbitrary finite product. For the common finite state type in that proof one can take the disjoint union of the width-specific table sets, interpreting a wrong tag at a position as a fixed default table and an incorrect list length as automatic failure. The hypotheses then hold even off the sampled supports.

After all replacements, condition on the oracle. The target suffix is uniform and independent of the list. [Lists.lean](Lists.lean) counts the Hamming balls exactly and bounds their union, allowing repeated predictions. Hence the probability of success on the full vector is at most
$$
2^{b+1-r}V(r,e)+\tfrac12\sum_{k=m+1}^n\delta_{n,k}.
$$

Choose $m=\lceil C\log_2 n\rceil$ with $C>2(a+5)$. The second term is $O(n^{-5})$ by the geometric tail. If $b\le n-m-\log_2 V(n,e)-5\log_2 n$, the first term is at most $2n^{-5}$. Even summing over all $(n+1)^2$ possible pairs of budgets and error counts leaves a summable bound in $n$. Borel–Cantelli proves the claimed eventual inequality. Independence of the success events across $n$ is unnecessary.

### What can actually be saved?

For exact recovery, enumerate the truth table of the YES predicate for each $k\le\lfloor c\log_2 n\rfloor$ for any fixed $c>0$. Its input has $2^{k+1}\le2n^c$ bits, so a depth-two disjunctive normal form has at most $2^{2n^c}+1$ gates. Send the remaining labels as advice. This achieves a logarithmic saving within the prefix model.

For errors, even a list ignoring the oracle suffices within $O(\log n)$ bits of the lower bound. A uniformly random center covers a fraction $V(n,e)/2^n$ of all targets. Choosing $\lceil(n+1)2^n/V(n,e)\rceil$ independent centers leaves fewer than one uncovered target in expectation. Fix a covering list for each $n,e$ in advance. Encode $e$ and the index, or send all $n$ bits directly when that would be shorter, reserving strings of length $n$ for direct transmission. These nonuniform lists give no efficient search algorithm for the best advice.

## Replay and limits

Build `Forrelation.Oracle.Machines` and `Forrelation.Oracle.Tables` with the [pinned project][setup] and expose their module roots and Mathlib on `LEAN_PATH`. With Lean 4.34.1 and Python 3.10 or later, from this directory run

~~~sh
sh replay.sh /path/to/crypto-notes > run.log
cmp run.log verified.log
~~~

The [runner](replay.sh) uses a fresh directory, rejects placeholders and warnings and checks [44 axiom reports](expected.log) and [ten finite test lines](test.log). The [extraction](extract.sh) copies the free-table proof and class predicate from the pinned Git object to avoid rebuilding unrelated imports. See [combined output](verified.log).

[The Python check](test.py) exhausts all sign tables at widths two and three. It uses four selected tables per width for the probability calculations, and checks both replacement orders and 48 frozen settings. For two label bits $a,b$, the two predictions $(b,a)$ and $(1-b,1-a)$ always include the truth. Each individual fixed prediction has zero marginal advantage. After the replacements, success is exactly one half. The second test has duplicate rows on some outcomes and final probability $3/8$. These deliberately small laws test the arithmetic only.

The Lean checks establish the finite statements described above. The use of the upstream diagonalization and circuit inequality, the conditioning estimates, the asymptotic deduction and the covering construction are written arguments. We did not rebuild the complete upstream separation proof.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/intro.tex#L21-L26
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L42-L55
[printed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L89-L97
[score]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L21-L42
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L14-L25
[inverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L27-L42
[quantum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/QuantumCircuit.lean#L165-L173
[shallow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L19-L32
[adaptive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L95-L139
[class]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Classes.lean#L16-L18
[countable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Classes.lean#L24-L48
[diag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L75-L97
[application]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle.lean#L20-L39
[slice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L24-L37
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds/Advantage.lean#L20-L21
[adv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds/Advantage.lean#L59-L72
[xi]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L53-L54
[setup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L1-L18
