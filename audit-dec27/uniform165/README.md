# Note 165 · How much of the verifier must change with the exponent?

**Only the word multiplier needs to change.** For each fixed source and each of the two conventions, there is one finite verifier program and there are positive integers $A,C,K$, all chosen **before** the exponent $d$. For each $d\ge1$, use multiplier $Ad$ or any larger integer. Every argument fits. Every test halts by $Km$ steps and the certificate equivalence holds for every eligible integer deadline. Here $m=\lceil Ct/\log^*t\rceil$ counts words, and $Km$ bounds one test.

This is a mathematical consequence of the inner tester and a new wrapper. [Finding 16](../../v1-audit/165/Width.md) identifies a missing fit requirement in the [two Lean specifications][statements]. [The earlier compiler](../repair165/README.md) repairs even a supplied narrow witness at each fixed exponent. That witness's code and time constants could depend on the exponent. This argument starts from the source machine. It gives a simultaneous choice for all exponents, including **one honest certificate shared by all sufficient widths at a fixed accepting input and deadline**. The instructions are shared across exponents within each convention. A RAM also includes its multiplier, so these are still different machines.

[Theorem 1.3][paper] only requires powers of two and lets the verifier depend on $d$. The [paper's model][model] even allows the time constant to depend on $d$. Under the fit requirement, every source needs [multiplier at least $d$](Bounds.lean#L125-L140) just to receive $t$ at $n=2^d$, $t=n^d$. At any smaller multiplier there are at most $(d-1)(d+1)<d^2+1$ bits. Thus the linear dependence on $d$ is optimal up to a source-dependent factor. The [prior fixed clocks](../clock165/README.md#the-exact-minimum-for-a-fixed-library-program) show that even without fit some sources force at least $d$ in both conventions. This establishes no new defect in Theorem 1.3 or in [the separation](../../v1-audit/165/Review.md).

## Fix the tester once

Write $\lambda(a)=\lfloor\log_2 a\rfloor+1$. Fix the source, with multiplier $c$, and a legal input $x$ of length $n\ge2$ when describing a run. The source uses $c\lambda(n)$ bits. The extra arguments never enter this width calculation, since [the maximum defining scale][scale] on the [legal input][input] is $n$.

* In the [library][library-follower], acceptance means halting with output exactly `[1]` by $t$ with an empty draw stream.
* [In memory][memory-follower], take the deterministic source without guesses. Acceptance in the formal statement means [standing at the accept instruction][runOn] after $t$ steps. To count the terminal instruction as a step, apply the construction to the source with a single unconditional branch prepended and all old targets shifted by one. [The earlier trace proof](../../verifier-width/Counted.lean.inc#L5-L45) identifies its answer at $t$ with the original formal answer at $t-1$ for $t>0$. The wrapper budget below includes executing its own terminal instruction.

Use the appropriate follower. Its [verifier][verifier] $V$ has fixed constants $h=V.\mathrm{size}$ and $D=V.C$. Set $C=D+1$. Apply [InMemory.exists_tester][tester] to $V,C$ **for either follower**. It produces a library program $p$ and constant $K_0$ before any exponent or input, allowing *arbitrary padding after the certificate*. In contrast, the existing [library wrapper][lib-wrapper] and [memory wrapper][mem-wrapper] select parameters using $d$. The latter's [loader][loader] even contains a repeated instruction list. We use the inner tester and replace that outer setup.

## Size the simulated run from the deadline

Let $t\ge n$, $s=\lambda(t)$, and set

$$
E=(c+1)h+c+D+5,\qquad B=(E+2)(D+1),\qquad r=Bs,\qquad R=2^r.
$$

The [certificate bounds][growth] give $m\le Ct$, $Ct\le m\log^*t$ and, crucially, **$s\le4m$** by applying the logarithm bound with both arguments equal to $t$. With $U=2^{c\lambda(n)}$, let $H=(U+2)^h+(U+2)^h t+U+n+2t+m+2$ be [the actual row bound][bound]. [Bounds.lean](Bounds.lean#L30-L91) proves

$$
n+t+m+4\le R,\qquad (t+1)^2<R,\qquad H^D<R.
$$

Indeed $T=2^s\ge4$, $U\le T^c$, and $U+2\le T^{c+1}$. Each summand, counting $2t$ twice as $t$, is at most $T^E$, including $m\le(D+1)t$. Thus $H\le8T^E<T^{E+2}$. The successor in $B$ covers $D=0$ as well.

For every $m$-word certificate $y$ and test word $u$ the virtual list is

$$
z=[n, u\bmod R, t]\mathbin{+\!+}x\mathbin{+\!+}(y\bmod R)\mathbin{+\!+}0^{R-(n+m+4)}.
$$

Reduction of $y$ is componentwise. [Its length and scale](Layout.lean#L27-L64) both equal $R-1$. Choose the virtual width $w=(r+1)(K_0+1)$ and let $N=2^w$. Then $(\mathrm{scale}(z)+2)^{K_0}=(R+1)^{K_0}\le N$. The [tester specialization](Transfer.lean#L24-L54) therefore halts with exactly the verdict of $V.\mathrm{Test}(x,t,y\bmod R,u\bmod R)$ by $K_0(m+r)$ virtual steps, since $\lambda(R-1)=r$. In particular the time does not scale with the physical width.

## Simulate without copying the input

Take $A=(B+1)(K_0+1)+1$. For any physical width $W\ge As$ we have $r\le w<W$. If $n\le t\le n^d$ then $s\le d\lambda(n)$, so multiplier $Ad$ works [with width determined by $n$ alone](Transfer.lean#L56-L60). This pointwise simulation also works at larger widths. No machine is allowed to choose its physical width after reading $t$.

The following construction uses only [library instructions][wordram] or [the in-memory instructions][memory]. Count $s$ by shifting a copy of $t$ right until zero. Compute $r,w$, then $R,N$ by shifting one, and the masks $R-1,N-1$. The constants $B,K_0+1$ and integers through $w$ fit, and $2N\le 2^W$. Use dedicated registers for these values and a fixed disjoint range for the registers of $p$. Those start at zero. No loop reads $d$ or counts the physical bits.

Use $[N,2N)$ for the simulated working memory, translating address $i$ to $N+i$. It starts at zero in either convention since $n+m<R\le N$. In memory it stays disjoint from all source and certificate cells. The virtual length instruction returns $R-1$. For a virtual input read at index $j$, return the header for $j=0,1,2$. For $j\ge3$, use these [exact address rules](Layout.lean#L67-L110).

| Physical layout | Header access | Remaining reads |
|---|---|---|
| Library array $[n,t]$ followed by $x,y,[u]$ of total length $L=n+m+3$ | Read entries $0,L-1,1$ and mask $u$ | If $j<L$, read index $j-1$ and mask the value. Otherwise return zero. |
| In-memory registers $n,t,u$ and cells $x,y$ | Reorder registers and mask $u$ | If $j<R-1$, load cell $j-3$ and mask the value. Otherwise return zero. The cells beyond $x,y$ in this region are still zero. |

The library guard matters at $j=L$. An unguarded read would leak the final $u$ into virtual padding. Neither convention copies $x,y$ or writes out the padding. Even a scan of $x$ could exceed the budget when $t=n$.

For completeness, simulate each instruction at a fixed block of labels. The invariant is equality of the virtual registers and working cells after zero extension, the translated program counter and retention of the most recent printed word. Ordinary arithmetic, constants and bit operations are followed by the $N-1$ mask. [The bit-vector checks](../repair165/Words.lean#L11-L61) include oversized shifts, comparisons and division by zero. In memory implement remainder by $a-\lfloor a/b\rfloor b$ using division result zero at $b=0$, and less-than by a branch selecting 0 or 1. Use scratch registers before writing a destination that aliases an operand. A draw is constant zero. Translate jumps within the program to the corresponding blocks, and direct every jump or fallthrough beyond the program to one epilogue. The tester halts with one printed word. Emit it and halt in the library, or branch to accept on 1 and reject otherwise in memory.

These blocks fit the following conservative counts. The shift loop needs a zero test, shift, increment and back edge per bit plus the final test. Reading the header, loading constants, computing the two widths, powers and masks and saving the header fit within 60 more instructions with room to spare. A virtual input read uses at most three header comparisons, one range comparison, one subtraction, one read and one mask, plus moves and jumps. A library equality test uses XOR and a zero branch and an unsigned comparison uses `less` and a zero branch. Constants 0 through 3 and the input limits can be kept in registers. A translated data load or store uses an address addition and the access. Each arithmetic block takes at most six instructions including truncation and control transfer. Allow 32 steps per virtual instruction and five for the epilogue. Thus [the charged budget](Bounds.lean#L93-L123) is

$$
20s+60+32K_0(m+r)+5\ \le\ (200+32K_0(1+4B))m=Km.
$$

The formal machines remain halted at later cutoffs. No small-input exception or asymptotic startup threshold is used. For $n=t=2$ we have $s=2$ and $m=2C$.

## Bad certificates and the order of choices

A [bounded replayer call][subcall] that times out or fails to return a singleton gives zero. A successful singleton $[v]$ gives $v+1$. [Row decoding][bound] subtracts one in the naturals, so failure and a successful zero both decode to the zero row. [This is checked directly](Transfer.lean#L9-L23). Such a row need not force rejection by itself. The [pair tests][pairs] apply to the decoded function of row index, and [soundness][soundness] assumes only that every required test passes. The [decision procedure][decision] bounds the subcalls even for bogus transcripts. The wrapper consequently halts on all legal certificates and test words. No guarantee for an incorrect argument count is needed.

* On acceptance, [completeness][complete] supplies one $y$ of length $m$ with each entry below $H^D<R$ passing every natural name. It survives projection unchanged at **all** $W\ge As$.
* Conversely, fix any physical width and one certificate passing all its test names. Project that certificate once. Every name $u<(t+1)^2$ is available and unchanged by projection. Hence every required ordered pair is checked with this same certificate and the source accepts.

[Transfer.lean](Transfer.lean#L62-L102) checks those quantifiers and agreement across widths for equal low $r$ bits. The time is per test, with no charge for enumerating the universal quantifier. The proof leaves the two different source conventions intact.

## Reproduce and scope

Run `sh replay.sh /path/to/crypto-notes` from this directory with the pinned checkout, Lean 4.34.1 via elan, Python 3.10+ and the sibling [repair165](../repair165/README.md) files. The runner checks the source revision and relevant tracked files. It reuses that package's light extraction of both instruction sets, the input type and scale, extracts the original `result` and `verdict`, and recompiles the reused word and projection checks. [Expected](expected.log) and [fresh](verified.log) axiom reports match. [Finite probes](check.py) separately check [these cases](check.log), including all read addresses at selected reduced widths, sparse reads at the asserted scales, and the eleven word operations. They do not run the upstream verifier.

The Lean checks cover the arithmetic, list semantics, fallback, conditional tester specialization and certificate transfer. The latter use explicit hypotheses for the upstream tester, its soundness and completeness and the physical implementation's verdict. The block simulation, its instruction counts and the combination with the original theorems are mathematical arguments here. This replay does not formalize the whole compiler or rebuild the original Mathlib proofs.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L34
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L5-L25
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L64
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L25-L39
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L25-L43
[library-follower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup/Verifier.lean#L31-L39
[memory-follower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/Speedup.lean#L22-L33
[runOn]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L75-L97
[verifier]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup/Verifier.lean#L47-L57
[tester]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/Speedup.lean#L35-L51
[lib-wrapper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup.lean#L87-L111
[mem-wrapper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/Speedup.lean#L187-L223
[loader]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/Speedup.lean#L53-L56
[growth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/Growth.lean#L17-L35
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup/Verifier.lean#L63-L82
[wordram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L11-L94
[memory]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L10-L88
[subcall]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Programming/Subroutines.lean#L77-L84
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup/Tests.lean#L25-L58
[soundness]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup/Verifier.lean#L86-L94
[decision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup/Verifier.lean#L121-L140
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup/Verifier.lean#L111-L119
