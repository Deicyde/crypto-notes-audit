# Note 156 · Completing the original two-query trial

**The original Lean sample and both NP questions suffice for a decision on every run.** After the replies, a different deterministic procedure needs at most **220 extra verifier evaluations in expectation**, on every input. Every path halts. The worst-case time can be exponential.

This resolves a limitation of the simplest completion considered in the [previous review][review]. On its example, testing every witness on every possible coin string whenever the first query flags the sample has exponential expected cost. The change here is to check **one selected witness** first. The earlier result with a first question shared across all inputs of one length uses a larger sample. Here the first question still depends on the particular input.

## What the theorem needs

[Corollary 10.3][paper] transfers the fixed-exponent classical circuit lower bound to three classes. For the last class the paper uses a generator and expressly permits abstention. [Lean's class][class] requires a worst-case polynomial-time trial, with no wrong answers and probability at least half of answering. Its [proof][proof] uses a different pair of queries and returns no answer on a flag. The [formal statement][corollary] and [transfer][main] only need containment of MA. The containment holds in the stated model.

We ask what happens when “two nonadaptive queries” is the total budget for an always-halting, zero-error decision in expected polynomial time. This requires an answer on every run and relaxes the worst-case time bound. By [Theorem 1.1][lower] the same circuit lower bound follows for this version as well. The new postprocessing is outside the worst-case time guarantee of Lean's trial. We do not claim a general conversion for arbitrary trials.

## The decision procedure

Fix an input $x$ and an [MA protocol][protocol]. Put $\ell=V.\mathrm{length}(x)$, $C=2^\ell$ and $W=2^{\ell+1}-1$. There are $C$ equiprobable coin strings and $W$ possible witnesses of length at most $\ell$, including the empty string. On a yes input some such witness has true acceptance probability $p\ge 2/3$. On a no input every witness has $p\le 1/3$. [Lean supplies this protocol for each MA language][equiv]. The [paper's exact-length version][ma] fits by rejecting witnesses of other lengths.

Use $N=\ell+2$, $T=12(2\ell+4)=24N$ and $m=6T=144N$. Use the same polynomial coin budget as the [original trial][proof]. Its first $m\ell$ bits supply [independent uniform blocks][blocks]. The remaining bits do not affect the counts. Write $j$ for a witness's acceptance count and $j_u$ for the count after XORing the same shift $u$ into every block. Shorter shifts are padded on the right with zeros. Ask the [original questions][queries] in [one tagged batch][tags].

1. Is there a witness and a shift of length at most $\ell$ with $|j_u-j|\ge T$?
2. Does some witness have $j>m/2$?

The witness cap applies to both questions. The [first test][tests] includes equality. The second excludes a tie. Trust the second reply when the first says no. Indeed, for a given witness the [average over full-length shifts][average] is $mp$. On an unflagged sample, $|j-mp|<T$, so completeness and soundness give the required strict separation.

On a flag, use only deterministic computation.

1. If the second reply is yes, scan witnesses in order of length, then lexicographically, stopping at the first strict majority on the **same** sample. Evaluate that witness on all $C$ coin strings. If its exact probability is **strictly greater than $1/3$**, accept. Even a witness with probability $1/2$ certifies a yes input, since soundness excludes it on every no input.
2. In every remaining case, including a negative second reply, evaluate all $WC$ pairs and accept exactly if some witness has probability at least $2/3$.

The second step always decides correctly by the MA conditions. All loops are finite. No oracle certificate, further randomness or extra question is needed. With $\ell=0$ the only shift is the identity, so there are no flags.

## Paying for the scan

Let $B$ denote a flag. For each fixed witness the unshifted frequency deviates from $p$ by at least $3/40$, **or** the shifted frequency deviates by at least $11/120$, whenever that witness and shift cause a flag. These tolerances sum to $1/6$. There are $W$ allowed shift strings, including shorter ones that duplicate padded shifts. The first event needs only a union over witnesses. The second needs a union over witness and shift pairs. No independence between their counts is assumed.

For either fixed frequency the one-sided probability at distance $a>0$ is at most $\exp(-2ma^2)$. Indeed, for a Bernoulli bit $X$ of mean $p$, the log moment of $X-p$ and its derivative vanish at zero. Its second derivative at $s$ is $q(1-q)\le 1/4$ with $q=pe^s/(1-p+pe^s)$. The log moment is thus at most $s^2/8$. Multiply moments over independent blocks and use Markov's inequality at $s=\pm4a$ for the two tails. A fixed XOR shift preserves the independent uniform law.

Since $e^{81/50}>5$ and $e^{121/50}>11$, the two unions yield

$$
\Pr(B)\le 2W e^{-81N/50}+2W^2 e^{-121N/50}
\le \frac{2W}{5^N}+\frac{2W^2}{11^N}
\le \frac32(2/5)^N .
$$

Here $2W\le 2^N$ and $4/11\le 2/5$. Even charging the entire scan and one exact witness test on every flag costs at most $Wm+C\le 73N\,2^N$ calls per flag. The expected cost is at most $219$, since $N(4/5)^N\le 2$ by checking through four and comparing successive terms thereafter.

## Paying for full enumeration

Let $F$ denote reaching step 2.

**Yes input.** Fix one witness of probability at least $2/3$ before seeing the sample. On $F$ either it fails to reach strict majority, or the selected majority has true probability at most $1/3$. In the latter case take a union over **all** witnesses of probability at most $1/3$. The events are bounded unconditionally, even though the selection depends on the sample. Each requires a one-sided deviation of at least $1/6$. Hence

$$
\Pr(F)\le (1+W)e^{-m/18}=(1+W)e^{-8N}\le (1+W)16^{-N}.
$$

**No input.** Now $F\subseteq B$ and every witness has $p\le1/3$. For one witness, one shift and one block, let $D$ be the shifted indicator minus the original indicator. XOR is an involution, so $D=1$ and $D=-1$ each have probability $b$ with $b\le p\le1/3$. Consequently

$$
\mathbb E[(5/4)^D]=1+b(5/4+4/5-2)\le61/60.
$$

Independence across blocks and Markov's inequality give

$$
\Pr\left[\sum D\ge T\right]
\le\left[(61/60)^{144}(4/5)^{24}\right]^N
<16^{-N}.
$$

The other sign has the same bound. A union over pairs gives $\Pr(F)\le 2W^2\,16^{-N}$.

Both prefactors $1+W$ and $2W^2$ are bounded by $4^N$. Thus $\Pr(F)\le4^{-N}$, and $WC\le4^N$ adds at most one expected evaluation. The combined bound is $219+1=220$. This counts deterministic calls to the verifier after the two oracle replies. The two polynomial-length queries use the usual oracle cost convention. Computing $\ell$, sampling and preparing the batch take polynomial time by [the original construction][proof]. Witness and coin enumeration use counters of $O(\ell+1)$ bits and can generate the next string with polynomial overhead per call. Each verification on these lengths also takes polynomial time. These bounds give expected polynomial time without storing exponentially large tables.

## Evidence and limits

Run `sh replay.sh` here with Python 3.10+ and Lean 4.34.1 available through elan. The script compares [Lean axiom reports](expected.log) and [exact test output](check.log) against a fresh run. See [the combined replay](verified.log).

* [Fallback.lean](Fallback.lean) checks the decision on an ordered list of witness counts given the MA conditions, the actual majority reply and the unflagged shift-average inequality. It also checks the event inclusion for the selected witness and the asymmetric split of a flag. Exact counts are mathematical data in this model. The algorithm evaluates them only when needed.
* [Budget.lean](Budget.lean) checks the sample algebra, the degree-six Taylor lower certificates for the exponentials, the moment bound and its strict power comparison. Given the corresponding tail counts, it combines the unions and proves the 220-call bound for arbitrary lengths.
* [check.py](check.py) tests all valid ordered verifier tables at $\ell=0,1$ with the original sample sizes. At $\ell=2$ it tests all valid triples of active rows at six blocks and pairs at twelve, padding remaining rows by rejection. Those reduced samples test the decision logic. For the [earlier review's examples][review] 00 and 10 it counts the original $4^{576}$ ordered samples exactly by multinomial grouping, checked against direct enumeration of smaller histograms. It also exercises a $1/2$ witness on 11 and a misleading $1/4$ majority preceding an honest witness on another yes instance.

The probability derivations, connection to the original definitions and machine-time argument are written proofs. The standalone Lean files use Std. They do not import the source, rebuild the MA lower bound or formalize the full probabilistic algorithm.

[review]: https://github.com/Deicyde/crypto-notes-audit/blob/5ecafe1322828115c23636cd4673961a0e3c51a2/v1-audit/156/Review.md
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/bound.tex#L33-L47
[ma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/definitions.tex#L11-L18
[class]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Definitions/Classes.lean#L30-L41
[corollary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Statements.lean#L55-L57
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Main.lean#L127-L131
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Statements.lean#L16-L17
[protocol]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/MerlinArthur.lean#L17-L26
[equiv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/MerlinArthur.lean#L54-L58
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Classes/Amplification.lean#L71-L81
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L24-L36
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L38-L55
[tags]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L75-L83
[queries]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L89-L107
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L109-L134
