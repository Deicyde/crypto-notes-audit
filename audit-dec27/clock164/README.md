# Note 164 · Can the end of a finite random tape defeat the read bound?

**A finite tape of independent, identically distributed words, followed by zeros, still gives a read lower bound for the actual five-block product.** The tape may have any length, even one chosen separately for each input size. Its end may be detectable. For all sufficiently large $n=5N$, with at most $2^{n^{1/4}/10}$ internal states, constant advantage on uniform inputs requires more than $n\log_2 n/2000$ input reads. This includes logarithmic work space.

This resolves the finite-tape case [left separate in finding 40](../../resource-counts/Reads.md#recovering-a-genuine-read-lower-bound) in this space range. The proof is an independent deduction from [Theorem 1.2][paper]. It leaves the upper end of the paper's space range open for this model. No numbered claim is contradicted.

## Which machine does this cover?

The [paper’s RAM remark][remark] counts input reads. Lean's [RAM theorem][ram] counts instructions and charges for the stream position, as [the authors explain][scope]. The [actual interpreter][draw] gives zeros after the last word. Merely sampling a fresh word on every request can change the output. Even a unary string of ones followed by zeros supplies a detectable deadline.

Use a fixed machine with $A$ internal states, including its work memory, registers, program counter, partial output and absorbing states for each answer and for failure. For the [source encoding][encoding], $a2^{w(s+a)}+3$ states suffice with $w$-bit words and $s$ memory words, for a program-dependent constant $a$. A nonzero write outside the memory limit or an output prefix incompatible with either answer goes to failure. The [memory condition and output test][limits] justify both changes. An input read uses the requested bit or a dummy query with fixed zero answer for an invalid address. The input length is fixed. The machine has no other access to the input, the position in the stream or a free clock.

Allow unbounded internal work. Charge at most $R$ input reads. For a fixed integer $D\ge0$, the first $D$ draws are independent with the same word law, chosen independently of the input. Every later draw returns zero. For mixtures, choose the pair consisting of the length and word law independently of the input. Given that pair and the input, the prefix still has the specified product law. Independence matters. If the length could equal the answer bit, a prefix of ones followed by zeros would reveal that bit on the first draw without an input read. This excludes the [arbitrary advice streams](../../resource-counts/Reads.md#how-one-stream-serves-all-inputs-of-a-length) that solve every Boolean problem in one scan. A [separate verification of the deterministic boundaries](../../v1-audit/164/Review.md) counts distinct remaining suffixes on successful paths. The [earlier simulation](../model164/README.md) handles fresh words without observable exhaustion or charges for the states of the generator.

## Quantitative claim

Give a correct answer score $+1$, a wrong answer $-1$ and no answer zero. Exceeding a limit or diverging gives no answer. Let $B$ be the mean score over uniform input and the tape, for the product in any of the [allowed bases][product]. Put

$$
m=8(R+1),\qquad S=\log_2(Am+1),\qquad
\varepsilon=\exp\big(-(n/S)^{1/3}\big).
$$

Assume $n/S\ge2^{1000}$ and $R\le n\log_2(n/S)/1000$. For every integer $L\ge2$ we obtain

$$
|B|\le \frac{AR(R+1)}L+4\varepsilon(R+1)A^2\sqrt L. \tag{1}
$$

There is no $D$ in this bound. The probability of a correct answer is at most $(1+|B|)/2$, even if some runs fail. Take $L=\lceil\varepsilon^{-2/3}\rceil$. The right side of (1) is at most

$$
\left[AR(R+1)+4\sqrt 2(R+1)A^2\right]\varepsilon^{2/3}.
$$

Under the bounds in the opening paragraph, $S\le n^{1/4}$ eventually. Then $\log_2(n/S)\ge(3/4)\log_2 n$ and $\varepsilon\le\exp(-n^{1/4})$. The polynomial factors in $R$ and $A^2\le\exp((\log_e 2)n^{1/4}/5)$ leave a vanishing bound, proving the asserted consequence. For $D=0$ the deterministic zero stream gives the direct branching program by compressing internal steps. If an answer is missing, supply a fair fallback bit. This keeps the expected score unchanged. The [randomized theorem][lean] and its [proof][lower] bound absolute mean score by $2\varepsilon$ after fair fallback, by also applying the theorem to the complemented outputs.

## 1. Split precisely at the last random word

Suppose $D>0$. Pad halts with dummy draws that preserve the answer. Absorb a deterministic silent loop as failure. Put the boundary **immediately after the D-th draw**, before the next instruction. For a run that gets there within budget, let $j\in\{0,\ldots,R\}$ be the number of reads before the boundary. Immediately after the $j$-th read let $u$ be the state and $t$ the number of draws already used. For $j=0$ use the initial state and $t=0$.

Let $P_{uv}$ be the probability, from state $u$, of making one fresh draw before any input read and landing at $v$ immediately after the draw. This matrix has nonnegative entries and row sums at most one. The dropped probability includes reaching a read first. Its powers have the same bounds. Since no input bit is inspected on such a segment, $P$ is independent of the input.

For each proposed $j$, generate the prefix through the $j$-th read using fresh words. In each segment leading to a read, discard that branch if it needs $D$ or more draws. This does not remove a genuine prefix. For every segment and state we can sample a table recording its next query, the two successors and its delay in draws, or failure. The law is finite. The segment ends before the next input bit is known, and unconsumed independent words are fresh. Sampling independent tables in each layer thus gives the right prefix law on each fixed input.

A prefix ending at $u$ contributes to a boundary state $v$ with weight

$$
K_{uv}(t)=\mathbf 1_{t<D}(P^{D-t})_{uv},
$$

where the expression is defined as zero for $t\ge D$. The remaining zero-stream computation starts at $v$ and has $R-j$ reads left. Compress its deterministic internal work through the next read or halt, padding halts and sending divergence or an extra read to failure. Every answering path has exactly one split. In the prefix table experiment **do not test the running total**. Even totals $t\ge D$ will be handled by the same sum.

## 2. Control the few reads near the boundary

Fix an input. On an unlimited fresh stream consider the number of draws before the $j$-th read, for $j\ge1$. Its probability of equaling $t$ is at most $Aj/(t+1)$. To see this, retain the machine state and the number of prior reads from zero through $j-1$. At each snapshot, either the target read occurs before another draw, the process consumes one draw and reaches a new snapshot, or it never reaches the target. This uses at most $Aj$ states, even if consecutive reads have the same draw count.

Write $p_x(t)$ for the hitting probability from snapshot $x$ at exactly $t$ draws. For any $s\le t$, splitting after $s$ draws gives $p_x(t)\le\sum_y p_y(t-s)$. The weights of the possible intermediate states are each at most one. Sum over $s$ and use $\sum_{r=0}^t p_y(r)\le1$ for each $y$. [Arrival.lean](Arrival.lean) proves the recurrence bound and its interval version.

Now put $h=\lceil D/L\rceil$. Replace the kernel by

$$
\widetilde K_{uv}(t)=\frac1h
\sum_{i=0}^{h-1}\sum_{b=1}^D
\mathbf 1_{t+i+b=D}(P^i P^b)_{uv}.
$$

For $t<D$ the multiplier on the true kernel is $\min(h,D-t)/h$. For $t\ge D$ it remains zero. Only $D-h+1\le t<D$ loses weight. The term for $j=0$ loses none. Since $(h-1)L\le2(D-h+1)$, the lost mass for each $j\ge1$ is at most $2Aj/L$. Sum over $j$ to obtain the first term of (1). [Window.lean](Window.lean) checks the index counts, including $h=1$.

## 3. Remove the large clock from the program

Take $M=(R+3)(D+1)$ and $\chi_k(a)=\exp(2\pi\mathrm{i}ka/M)$ for $0\le k<M$. Each sampled segment has delay less than $D$, so $t\le RD$. For the indicated indices $t+i+b$ and $D$ are both below $M$. Finite Fourier inversion therefore checks equality without wraparound.

Define two matrices for each frequency,

$$
X_k=\sum_{i=0}^{h-1}\chi_k(i)P^i,\qquad
Y_k=\sum_{b=1}^{D}\chi_k(b-1)P^b,
\qquad C_k=\chi_k(1)\overline{\chi_k(D)}X_kY_k.
$$

Then

$$
\widetilde K_{uv}(t)=\frac1{Mh}\sum_{k=0}^{M-1}\chi_k(t)(C_k)_{uv}. \tag{2}
$$

[Fourier.lean](Fourier.lean) checks orthogonality, Parseval and the two sums for a supplied primitive unit root. [Kernel.lean](Kernel.lean) proves the matrix identity with the factor $Mh$ cleared, using the rule for composing powers. This also kills all the spurious paths with $t\ge D$. A single term need not vanish on such paths.

The sum of coefficient magnitudes in (2), **including all endpoint pairs**, is bounded independently of the tape length. The sum of squares in a row of each $P^i$ is at most one. Parseval gives

$$
\sum_{k,u,w}|(X_k)_{uw}|^2\le MhA,\qquad
\sum_{k,w,v}|(Y_k)_{wv}|^2\le MDA.
$$

Apply the triangle inequality and Cauchy–Schwarz to the sum over $k,u,v,w$. Repeating the missing endpoint multiplies each squared sum by $A$. Hence

$$
\frac1{Mh}\sum_{k,u,v}|(C_k)_{uv}|
\le\frac{\sqrt{(MhA^2)(MDA^2)}}{Mh}
=A^2\sqrt{D/h}\le A^2\sqrt L. \tag{3}
$$

[Energy.lean](Energy.lean) verifies the row estimate, the passage from Parseval to these two bounds and the squared four-index estimate. This step requires no column-sum hypothesis.

## 4. One frequency uses only a small phase register

Fix $j,u,v,k$ with nonzero coefficient, and put $a=(C_k)_{uv}/|(C_k)_{uv}|$. We need the real part of $a\chi_k(t)$ times the sign of the answer on the continuation from $v$. Only prefixes arriving at $u$ should count.

Use the $m$ vertices of the regular polygon on the unit circle as the register, starting at 1. On seeing delay $d$, from vertex $c$ choose a vertex with conditional mean

$$
\lambda\chi_k(d)c,\qquad \lambda=\cos(\pi/m).
$$

Such a distribution exists because the polygon contains the closed disk of radius $\lambda$. Draw its transitions independently at successive prefix layers. The phase does not affect the machine path. Conditional on that path, the expected final phase is $\lambda^j\chi_k(t)$ by multiplication of characters. [Rotate.lean](Rotate.lean) proves the expectation identity from the one-step means. Also

$$
\lambda^j\ge1-j\pi^2/(2m^2)>1/2.
$$

On arriving at $u$, switch to $v$ without changing the phase and follow the zero tail. Otherwise go to a failure state. If the final phase is $c$ and the continuation answers, keep its bit with probability $(1+\operatorname{Re}(ac))/2$ and flip it otherwise. Give failure a fair bit. All choices can be drawn in advance for every layer and state. For $j=R$ the output table itself handles the switch and the test for an answer with no further reads. The same description works at $j=0$.

[Phase.lean](Phase.lean) compiles every deterministic choice of these tables into the [actual program type][program] with $R$ layers and width $Am+1$. It proves equality of the output with the trace calculation. The accumulated number of draws never appears in the state. Large tables are permitted by [Definition 1.1][remark], which imposes no uniform construction-time bound. This is a separate program distribution for each choice of $j,u,v,k$. The Fourier coefficients themselves need not be probabilities.

The mean score of each such program distribution has absolute value at most $2\varepsilon$ by [Theorem 1.2][lean] applied also to its complement. Dividing by $\lambda^j$ bounds the contribution for a unit coefficient by $4\varepsilon$. Sum with the absolute coefficients in (3) over $R+1$ possible values of $j$ and add the loss from Step 2. This gives (1) for each fixed length and word law. Averaging gives the same bound for any allowed mixture.

## Replay and limits

Set up Mathlib from [the pinned project][setup]. From this directory, with the source revision present in the Git checkout, run

```sh
review=$PWD
repo=/path/to/crypto-notes
(cd "$repo/notes/000017-index-of-encryption-and-complexity-notes" && lake env sh "$review/replay.sh" "$repo") > run.log
cmp run.log verified.log
```

The [runner](replay.sh) uses Lean 4.34.1 in a fresh directory, rejects placeholders and warnings, and matches [39 axiom reports](expected.log). [extract.py](extract.py) copies the source bit type, layer, run, program and evaluation declarations unchanged from Git. The other files prove supporting mathematics. The interpretation of the RAM, probability decomposition, choice of root and polygon laws, the application of the upstream lower bound and the final asymptotic deduction are written arguments. The replay does not rebuild the product theorem or check the complete deduction as one Lean theorem.

[finite.py](finite.py) independently compares four small machines on every two-bit input under twelve choices of parameters. Exact rational arithmetic checks 192 cases, including a case in which smoothing cuts the signed expectation from one to one half. The script also evaluates 3,784 kernel entries and 15,392 frequency and layer combinations numerically to tolerance $10^{-9}$. Fourteen input cases have nonzero individual late terms that cancel in the sum. See [finite output](finite.log) and [combined replay](verified.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L19-L29
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L9-L13
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L16-L52
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L62-L79
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L18-L25
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/LowerBound.lean#L16-L44
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L126-L142
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L47-L84
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/README.md#L31-L38
[draw]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L43-L79
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L81-L99
[setup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L1-L18
