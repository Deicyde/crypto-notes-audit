# Note 140 · What must the classical simulator output?

**Theorems 1.1 and 1.2 pass this check.** The [paper][paper] and [Lean][intro] ask for an estimate of a probability. A deterministic tree with finite binary fractions at its leaves suffices even at the explicit query budget of Corollary 7.2. The size of the set of possible answers matters. At error $1/4$ and failure probability $1/8$, a two-query quantum algorithm can force **linear** classical depth if only two distinct numerical answers are available. Three answers suffice for depth independent of the input length at these fixed parameters.

## What is being compared

* The [algorithm][algorithm] starts in a normalized state independent of the input, uses a finite workspace, alternates queries with input-independent unitaries and finally reports a Boolean function of a basis measurement. [Acceptance][prob] sums squared amplitudes over outcomes reporting true. The outer probability in Theorem 1.1 is over a [uniform input][uniform]. A single deterministic tree must work on at least a $1-\delta$ fraction of these inputs, including those with absolute error exactly $\epsilon$ as successes.
* The [proof][proof] uses one constant $2^{26}(4/\ln 2)^3$ for all parameters. It uses $T\ge1$ as an upper bound, so zero-query algorithms on nonempty inputs are included. When $n=0$ the formal query register is empty and has no unit vector, even with workspace. If a convention permits a no-query algorithm on the empty input, its acceptance is constant and a depth-zero tree suffices.
* The [product-space result][tail] supplies values in $[0,1]$ and caps queries on **every input**. The top theorem omits that range guarantee, but the [conversion][convert] preserves evaluations and the [median tree][median] already has it. The expectation and mean-square bounds are separate. The [paper][conventions] calls for distinct queries. The formal tree type permits repeats, which [pruning](Tree.lean) removes without increasing depth or changing an evaluation.
* In [Theorem 1.2][inf] one coordinate witnesses both influence bounds, where the paper writes two maxima. [The proof][infproof] explicitly accounts for resampling leaving a uniform bit unchanged half the time. On the same bit, the square of the absolute-change mean is at most the mean squared change, and $1350^2<2^{21}$.

### The oracle convention

The [phase oracle][phase] applies $(-1)^{b x_i}$ to $|i,b\rangle$. Conjugating its answer bit by Hadamards gives the ordinary bit XOR query with one call. The $b=0$ subspace also permits padding halted branches. Finite intermediate measurements can be deferred by retaining their outcomes coherently and controlling subsequent operations on those records.

[Section 4.1][conventions] allows a general unitary depending on $i,x_i$. This generality is covered directly by [QuantumAccess][access] and the [proved product-space theorem][productproof]. If the gate varies between rounds, include a clock in the answer register, take the direct sum of the round-specific gates and advance the clock between calls. Branch choices can likewise be retained in a control register. There is no query overhead in this model.

The distinction matters for **exact implementation of a gate**. For a single input bit, consider the two gates $I$ and $\operatorname{diag}(1,i)$. A one-phase-call implementation returning all additional registers to the same fixed state would have relative operator $V^*\big(\operatorname{diag}(1,-1)\otimes I\big)V$, where $V$ is the initial isometry. This operator is Hermitian. No unit-modulus multiple of $\operatorname{diag}(1,i)$ is Hermitian, so even separate global phases cannot make this work. Two bit calls suffice by computing the bit, applying the selected gate and uncomputing. This is a statement about implementing the entire unitary with fixed final workspace. It gives no lower bound for simulating its acceptance probability.

## Finite answers under the exact printed budget

Let $k=\lceil\log_2(3/\delta)\rceil$. Before rounding its constant up, the [Lean derivation][constant] gives depth at most

$$
58{,}982{,}400\,T^5 k^3/\eta^3+k
\le 58{,}982{,}401\,T^5 k^3/\eta^3
$$

at accuracy $0<\eta\le1$, with failure at most $3/2^k$. Use $\eta=31\epsilon/32$. Since $58{,}982{,}401\cdot32^3<2^{26}\cdot31^3$, this stays within the [printed][printed] $2^{26}T^5k^3/\epsilon^3$. Round each output down to a multiple of $1/M$, where $M$ is the least power of two at least $128/\epsilon$. The error added is at most $\epsilon/128$. Reachable outputs already lie in $[0,1]$. Unreachable leaf labels can be clipped before rounding.

This also gives an exhaustive construction for rational parameters and a quantum description from which the acceptance on each explicit string can be approximated to within $\epsilon/128$. Compute such a rational table without using any bits of the unknown input. Enumerate the finitely many trees up to the floored depth budget over this grid until one has error at most $126\epsilon/128$ against the table on at least a $1-\delta$ fraction. A tree exists by the preceding bound since $124+1+1=126$. Its true error is at most $127\epsilon/128$ there. This uses no exact comparison of unknown real amplitudes. The formal statement allows arbitrary real parameters and complex amplitudes. For such data the finite tree existence still holds, while the exhaustive construction requires the stated numerical access. No running-time guarantee follows.

## Exact alphabet size for a length-independent bound

Fix $0<\epsilon<1/2$. Ask for the least $B$ such that for every fixed $T\ge1$ and $0<\delta\le1/2$ there is some finite depth bound independent of $n$ for all the algorithms in Theorem 1.1, using at most $B$ distinct real outputs per tree. Then

$$
B=\left\lfloor\frac{1}{2\epsilon}\right\rfloor+1.
$$

For $1/2\le\epsilon\le1$ one constant answer $1/2$ works. The exact alphabet question allows the depth bound to depend on $\epsilon$ without prescribing the original constant.

**Upper bound.** Divide $[0,1]$ into $B$ equal intervals and round to their midpoints. Apply Theorem 1.1 at accuracy $\epsilon-1/(2B)>0$. If $1/(2\epsilon)$ is nonintegral, the matching lower bound follows by selecting among $B$ equally spaced probabilities including zero and one. A constant number of selector bits gives each positive mass. Choose $\delta$ below the least mass. Consecutive targets are more than $2\epsilon$ apart, so every one needs its own output.

**The boundary case.** Suppose $1/(2\epsilon)=q$ is an integer at least two. Read $s=\lceil\log_2 q\rceil$ selector bits. On selector zero, read one extra endpoint bit and report it. For selector $j=1,\dots,q-1$, read one uniformly chosen bit from an independent block of $m$ data bits, with $m$ odd. If that bit is zero accept with probability $(2j-1)/(2q)$, otherwise with probability $(2j+1)/(2q)$. Remaining selectors can return zero. This uses $s+1$ queries. Coherent random choices with their records retained realize the classical mixtures in the finite quantum model. At data weight $w$ the acceptance is

$$
p_j(w)=j/q+(w/m-1/2)/q.
$$

Take $\delta=1/(4\cdot2^s)$. Each endpoint has probability at least $2\delta$, so two distinct outputs are needed, one at most $\epsilon$ and one at least $1-\epsilon$. With at most $q$ outputs some open interval $(j/q-\epsilon,j/q+\epsilon)$ must be empty of outputs. There are $q-1$ disjoint such intervals and the endpoint outputs belong to none. On this selector the simulator must be accurate at least three quarters of the time. Every accurate output tells which side of $j/q$ the acceptance lies on, hence decides majority. The independent unused endpoint bit may be fixed to a value preserving at least this accuracy.

For $q=2$ this is a two-query algorithm, $\delta=1/8$ and $p_1(w)=1/4+w/(2m)$. Equivalently one may use $p_1(w)=w/m$ in this case. The majority threshold and the lower bound are the same.

### Why adaptive queries still need linear depth

Remove repeats and pad with distinct data queries to depth $D$ (the bound is immediate if $D\ge m$). Given any transcript, the unqueried $r=m-D$ bits remain independent and fair. Every transcript of length $D$ has probability $2^{-D}$ even when the queried positions adapt to earlier answers. Write $z$ for the observed sum in signs and $U$ for the sum of the remaining signs.

By symmetry, the best conditional success bias (twice the success probability minus one) is $\Pr(|U|<|z|)$. Ties in the total are impossible. There are at most $|z|$ possible values in this interval of the correct parity. Each has probability at most $\binom r{\lfloor r/2\rfloor}/2^r\le1/\sqrt{r+1}$. Averaging and using $\mathbb E z^2=D$ bounds the bias by $\sqrt{D/(r+1)}$. Thus success at least $3/4$ forces **$5D\ge m+1$**. This lower bound concerns the restricted alphabet only.

## Verification and limits

[DecisionTree.lean](DecisionTree.lean) is the byte-identical [upstream core-only definition][tree], included under the repository’s [CC0 option][license]. The replay checks its digest. [Tree.lean](Tree.lean) uses it directly to verify pruning and relabeling. It also checks the integer error margins, depth arithmetic and unnormalized Hadamard identity. [Peak.lean](Peak.lean) proves the binomial peak estimate. [Majority.lean](Majority.lean) proves the bias and depth bounds by counting sign completions for arbitrary predictions on every full transcript, with zero contribution from ties. [Python](check.py) separately counts all prefix cells up to 13 data bits, checks binomial counts through 65 bits and tests the rounding and alphabet boundaries with exact rational arithmetic.

The correspondence between uniform adaptive transcripts and the counting model, the quantum constructions, compression argument, real rounding, exhaustive search and packing arguments are written proofs. The replay does not rebuild the upstream Mathlib development. This review covers the two introduction theorems and their query-model dependencies.

Run with Lean 4.34.1 through Elan and Python 3.10 or later.

~~~sh
sh replay.sh > replay.log
cmp replay.log expected.log
~~~

The replay rejects proof placeholders and warnings and compares [31 axiom reports](expected.log) and [Python output](expected-python.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/intro.tex#L9-L24
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/Introduction.lean#L18-L27
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Queries.lean#L45-L76
[prob]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/States.lean#L41-L46
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Basics/Uniform.lean#L17-L24
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Simulation.lean#L41-L58
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/ProductSpaces.lean#L73-L101
[convert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Basics/Uniform.lean#L43-L76
[median]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Simulation/Approximation.lean#L63-L86
[conventions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/certificates.tex#L5-L8
[inf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/Introduction.lean#L39-L54
[infproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/InfluentialVariable.lean#L76-L95
[phase]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Queries.lean#L27-L28
[access]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Definitions/ProductSpaces.lean#L130-L147
[productproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Simulation/ProductSpaces.lean#L53-L108
[constant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Simulation/ProductSpaces.lean#L85-L98
[printed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/simulation.tex#L4-L15
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/DecisionTree.lean#L1-L35
[license]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/README.md#L5
