# Note 156 · Can two questions always give an answer?

**Corollary 10.3 survives, even with a stricter requirement.** An MA verifier can be simulated with zero error, always halting in expected polynomial time, using just two nonadaptive NP queries in total. The first query can be shared by *every input of the same length* on a common random sample. The sample size matters. Keeping Lean's sample size and doing a full enumeration whenever the trial abstains can cost exponentially many verifier calls in expectation.

## What the source requires

The [paper][paper] explicitly permits giving no answer. In [Lean's class][class], one polynomial-time trial must give a correct answer with probability at least half and may otherwise abstain. The [formal statement][statement] needs only the [inclusion of MA][main]. The [proof guide][guide] describes a different argument from the paper's. Lean asks if **some** witness and shift disturb the sample, then uses a second question about a strict majority. The questions are [sent together][tags]. A negative first answer certifies the sample. A positive first answer leads to [abstention][trial]. Repeating until success would allow more than two questions.

Write $\ell$ for the witness cap and number of random bits per run of the [verifier][protocol]. Write $m=6T$ for the number of independent runs on a shared sample. A shift XORs a single string into every block, with shorter shifts padded on the right by zeros. For a fixed witness let $j$ be the number of acceptances and $j_u$ the count after shift $u$. [The test][sample] flags $|j_u-j|\ge T$, **including equality**. [The original parameters][queries] are $k=2\ell+4$, $T=12k$, $m=72k$.

## A concrete obstruction to the simplest change

Use the language of strings starting with 1. On inputs of length $n\ge2$ take $\ell=n$. Use the following verifier, rejecting overlong witnesses. Handle shorter inputs directly.

| Input prefix | Acceptance rule |
| --- | --- |
| 10 | The first two coins differ from 00. |
| 00 | The first two coins equal 00. |
| 01 | Always reject. |
| 11 | Reject short witnesses. Accept the all-ones witness. For each other full witness, take its bitwise complement $v$ and accept if the binary inner product of $v$ with the coins is 1. |

This satisfies the [paper's requirements][ma] and the formal ones. Completeness on 10 is $3/4$ and on 11 is 1. Soundness on 00 is $1/4$ and on 01 is 0. At length two there are 576 blocks. If every block is 00, the two replies are (bad, no majority) on 10 and (bad, majority) on 00. Repeating 01 reverses them. Each sample has positive probability. No fixed function of the two replies alone can replace abstention on these inputs.

Now take prefix 11. Put $d=12(\ell+2)$, so $m=12d$ and $T=2d$. The nonconstant tests run through all $N=2^\ell-1$ nonzero masks. Every shift preserves or flips a given parity, and some shift flips it. The flipped count is $m-j$, so the bad event for that mask is precisely $j\le5d$ or $j\ge7d$. For distinct masks the pair of linear forms maps a uniform block uniformly onto two bits. The upper-tail events are therefore pairwise independent over the whole sample. Mutual independence is unnecessary.

Let $q=\Pr[\mathrm{Bin}(12d,1/2)\ge7d]$, $D=7^7 5^5/6^{12}$ and $C=D^{12}\approx7.45857$. Then

$$
\frac{1}{(m+1)D^d}\le q\le\frac{1}{D^d}.
$$

Indeed, with success probability $7/12$, the ratio of adjacent masses is $7(m-j)/(5(j+1))$. The mass at the mode $7d$ is at least $1/(m+1)$. There it is $D^d$ times the fair mass, and this multiplier only increases on the upper tail. Comparing the one term gives the lower bound, and summing gives the upper bound.

Since $D^d=C^{\ell+2}$ and $7<C<15/2$, we have $Nq<1$. Counting just upper tails and subtracting all pair intersections gives

$$
\Pr[\mathrm{bad}]\ge Nq-\binom N2 q^2\ge Nq/2.
$$

On a bad sample, suppose we evaluate **all** $(2^{\ell+1}-1)2^\ell$ witness and coin pairs to decide exactly. The expected number of extra calls is at least

$$
\frac{(8/C)^\ell}{4C^2(m+1)},
$$

which grows exponentially. At $\ell=512$ the exact one-sided calculation already gives over 1.43 trillion expected extra calls. This lower bound concerns only that full enumeration. On prefix 11 even the original second reply is always correct. The language itself is trivial. The source never proposes this fallback.

## A single batch that always suffices

Start with the common polynomial length $\ell(n)$ in the MA definition. Reject invalid witnesses and ignore padding coins as needed. A variable-length protocol can first be [padded to a common bound][pad]. Take **$k=n+4\ell+4$** and again $T=12k$, $m=72k$. Send two tagged queries to one NP language.

1. Given $1^n$ and the sample, is there *any* input of length $n$, witness and shift of lengths at most $\ell$ for which the test flags a change?
2. Given the actual input and the sample, is there a witness of length at most $\ell$ with strictly more than half the runs accepting?

Both certificates can be checked in polynomial time. If the first answer is negative, average over all full-length shifts. Each block becomes uniform, so the [average shifted count][average] is $mp$ for true acceptance probability $p$. All shifted counts are strictly within $T$ of $j$. Hence $p\ge2/3$ forces $j>m/2$ and $p\le1/3$ forces $j<m/2$. Use the second reply. If the first answer is positive, enumerate all witness and coin pairs **for the actual input only**, without any further queries. Accept exactly when some witness has acceptance probability at least $2/3$.

Here is an independent bound for the cost of this branch. For a fixed input, witness and shift, a block's shifted indicator minus its original indicator is $X\in\{-1,0,1\}$. The two nonzero values have equal mass because shifting is an involution. Thus $\mathbb E[(6/5)^X]\le61/60$. Independence across blocks and Markov's inequality give

$$
\Pr\left[\sum X\ge12k\right]
\le\left[(61/60)^{72}(5/6)^{12}\right]^k < 2^{-k}.
$$

The same holds for the other tail, consistent with the [upstream bound][tail]. There are fewer than $2^{n+2\ell+2}$ triples. The probability of any flag is at most $2^{-2\ell-1}$. Full enumeration costs fewer than $2^{2\ell+1}$ verifier calls. It adds at most one call in expectation, with polynomial overhead per call. Every path halts, even though the worst-case time can be exponential.

Consequently the MA lower bound transfers under this interpretation too. The argument uses the upstream MA lower bound as a premise. It makes no claim that every two-question trial can be completed with two questions by the same method.

## Evidence and scope

[Sample.lean](Sample.lean) uses the [extracted definitions](sample.py) for the count identity, threshold and actual 576-block test ([output](Sample.log)). [Batch.lean](Batch.lean) checks the binomial estimates, constants, decision inequalities, pair correction, moment and exponent budget ([output](Batch.log)). The distributional, algorithmic and complexity arguments above are written proofs. These checks do not build the entire upstream project.

[tails.py](tails.py) checks the flags, all 388,624 truth-table and histogram pairs at four smaller sample sizes, 10,548 mask pairs and exact rational tails through $\ell=512$ ([output](tails.log)). The reported interval uses the pair correction for the lower endpoint and the union bound $2Nq$ for the upper endpoint. It bounds expected calls on prefix 11.

Replay with Python 3.10+, Lean 4.34.1, the project's compiled Mathlib on LEAN_PATH and SOURCE set to the pinned checkout.

~~~sh
python3 -I -B sample.py "$SOURCE" | lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true --stdin
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Batch.lean
python3 -I -B tails.py
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/bound.tex#L33-L47
[ma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/definitions.tex#L11-L18
[guide]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/README.md#L49-L55
[class]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Definitions/Classes.lean#L30-L41
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Statements.lean#L55-L57
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Main.lean#L127-L131
[protocol]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/MerlinArthur.lean#L17-L26
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/MerlinArthur.lean#L39-L58
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L24-L36
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L38-L55
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L57-L71
[tags]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L75-L82
[queries]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L88-L115
[trial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/LargerClasses/ZeroError.lean#L118-L134
