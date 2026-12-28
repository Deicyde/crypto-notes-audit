# Note 148 · The paper and Lean disagree on the input 0

**Theorem 1.2 survives.** For every oracle whose tables satisfy the promise, the paper's separating language rejects the one-bit string `0` and Lean's accepts it. An entire length of inputs can differ this way. Both constructions still give one oracle and one quantum language outside the union of the counting hierarchies over all primes, as required by the [paper][theorem] and [Lean][goal].

The [earlier length check](../../findings-66-68/Forrelation.md) concerned the number of entries in the two lists. The discrepancy here concerns the strings in the language used to prove the oracle separation. Every list in this check has exactly $2^k$ entries.

## Where the witnesses differ

The [paper][paper] and the [table code][tables] use the oracle answers at strings of length $k+1$ as the two lists. Write $b_k$ for the YES bit of this table. The two language tests are

| Construction | Answer on a string $x$ of length $k$ | Number accepted among all $2^k$ strings |
| --- | --- | ---: |
| [Paper, Section 6.5][paper] | $b_k$ if $x=1^k$, zero otherwise | $b_k$ |
| [Lean, forrelatedLengths][tables] | $b_k$ | $2^k b_k$ |

For $k=1$ the unnormalized Walsh transform of two signs has one entry $\pm2$ and the other zero. Thus the [score][score] has magnitude $1/\sqrt2$. NO is impossible, and the negative sign is outside the promise. Every promised oracle has $b_1=1$. Both languages contain `1`. Only the Lean language contains `0`. More generally, a YES table makes them disagree on a fraction $1-2^{-k}$ of that length.

The [formal quantum algorithm][program] also differs from the proof in print. The paper's one-query test accepts with probability $(1+F)/2$. The oracle program in Lean uses two queries per trial and accepts with probability $F^2$, as [disclosed in the source][alternative]. The absolute value in the NO condition matters. One trial has probability at least $0.36$ on YES and at most $0.0001$ on NO. The [three-copy OR][repeat] gives the necessary bounded error, and a polynomial-time check that all input bits are ones recovers the paper's language. Conversely, running the paper's decider on $1^{|x|}$ gives the Lean language. The [separate one-query statement][one] uses a phase oracle and is compatible with this implementation.

## Why the separation transfers

The [formal diagonalization][diag] already tests the input $1^k$. There the two answers always agree. The [application][apply] first fixes a countable family covering the class for **all** oracles. It combines these families over the primes, then selects a single oracle. There is no interchange of the oracle and prime quantifiers.

An alternative check starts with a candidate decider for the paper's language. On input $x$ of length $k$, call that decider on $1^k$. Its answer is the Lean label. At the level of [shallow machines][shallow] this simply selects the circuit already provided at $1^k$, with the same budgets. The reindexed machines still form a countable family. The [construction of the cover][cover] includes the polynomial quantifier descriptions, so reindexing works even if a different description is needed for each prime.

Countability is essential here. For an already chosen oracle one bit of advice per length, $b_k$, solves the task. For instance, a map that ignores its oracle and outputs the chosen length language has a constant circuit on each input. The [individual shallow predicate][shallow] allows these maps. The claim that one oracle defeats **every** such map would be false. The [actual cover][class] fixes its countable index type in advance.

## Does using natural-coefficient polynomials restrict the class?

The [paper][quant] uses a polynomial number of witness bits at each quantifier. [Lean][defs] uses exact lengths given by polynomials with natural coefficients. Even if one allows polynomial-time length rules with an integer polynomial upper bound, the same languages result. There is a small pitfall when a universal quantifier precedes counting modulo two.

The [pair codec][codec] writes $(x,y)$ in $3+2(|x|+|y|+\#1(x)+\#1(y))$ bits. Indeed it uses one node for the pair, one terminating leaf per list, and a list node followed by a one-bit false or three-bit true for each element. Hence the next input length can depend on the **contents** of the current witness. With empty $x$ the witnesses `0` and `1` give lengths five and seven.

For a fixed sequence of quantifiers, keep both the true transcript and its padded version. At each level choose a natural-coefficient polynomial in the padded input length bounding the number of true witness bits. Such a bound exists by induction. The encoding is linear in the two lengths, and the padded input contains the original input. There are only a fixed number of levels. Equivalently choose a polynomial bound in the original input length and evaluate its monotone majorant at the larger padded length. Zero-extend valid witnesses on the left, so each gets exactly one representative. Recover the original transcript by decoding recursively and computing the intended widths in order.

An invalid witness must contribute false at an existential or modular quantifier and true at a universal quantifier. These are required answers from a **whole remaining sequence** of tests. Constant true at every leaf fails when the next test counts two true children modulo two. A correct suffix passes a false request to all children. For true it passes true to every child at ordinary quantifiers, and to just the zero child at modular ones. There is always at least one child, even for a zero-bit witness. Induction gives the requested bit for every prime. All bookkeeping is polynomial time at the final predicate. This also handles a polynomial-time transformation of the original input, such as the unary substitution above, by starting the true transcript with the transformed input.

## A stronger test of the quantifiers

[The probability calculation](Distribution.md) gives a distribution on promised oracles under which every covered decider almost surely has average error tending to **one half**. Each length gets equal weight. For Lean we average over all strings within that length. For the paper we test $1^k$. Averaging the paper's language over all strings would instead allow a constant rejector with error at most $2^{-k}$ at length $k$.

The source's use of Baire category alone would not justify that statistical claim. In fact, in the product topology on promised tables a typical sequence in the sense of Baire category makes the constant rejector's average error oscillate between lower limit zero and upper limit one. Starting after any finite prefix, append enough YES tables or enough NO tables to overwhelm the prefix. [Both labels exist](../../findings-66-68/Forrelation.md) at every $k\ge2$. Each strict tolerance and lower bound on the endpoint therefore gives an open dense set of sequences having a qualifying initial segment. Intersect these sets for both labels over integer bounds and reciprocal tolerances. This is compatible with the existence theorem and shows why the choice of measure matters.

## Reproduction and scope

Run `sh replay.sh` here with Lean 4.34.1 and Python 3. The [runner](replay.sh) checks [22 axiom reports](expected.log) and [the exact enumerations](check.log). It uses Std and does not rebuild upstream Mathlib.

* [Labels.lean](Labels.lean) proves the conversions, the single-bit difference given $b_1=1$, both layer counts and the arbitrarily long block estimate.
* [Padding.lean](Padding.lean) verifies the modular padding failure and the corrected simulation for every finite quantifier sequence, with transcript-dependent branch counts. The encoding, polynomial bounds and translation to the class definition are written arguments.
* [Variance.lean](Variance.lean) checks the finite second-moment argument under the hypotheses in [the supplement](Distribution.md). The analytic estimates and the passage to almost sure convergence are written arguments.
* [check.py](check.py) uses exact integer tests on every two-list input through $k=3$, checks 2,044 pair lengths and compares 17,280 small quantifier games. The first two table sizes admit no NO instance.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/intro.tex#L23-L26
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L42-L54
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L18-L27
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L89-L96
[quant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L85-L87
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L69-L86
[score]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L21-L42
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L14-L41
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/QuantumCircuit.lean#L157-L173
[alternative]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/QuantumCircuit.lean#L5-L12
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Repetition.lean#L107-L133
[diag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L47-L97
[apply]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle.lean#L20-L39
[shallow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L19-L32
[class]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Classes.lean#L16-L18
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Classes.lean#L83-L118
[codec]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L23-L108
