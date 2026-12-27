# Note 150 · How many errors can a small circuit make?

**Both witnesses in [finding 105](../../v1-audit/150/README.md) pass a stronger test.** For each fixed depth $D≥3$ and all sufficiently large input lengths, a depth-at-most-$D$ circuit with at most $B/8$ gates must disagree with the chosen cubic on **more than a $1/(4B)$ fraction of the full truth table**. The scale $B$ is specific to each witness. In particular, for the paper’s parameters the circuit may have $2^s$ gates and must err on more than a $2^{-(s+5)}$ fraction. This is a small error guarantee. It gives no constant error bound.

[Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/intro.tex#L26-L28) asks for an explicit family at each depth. [Lean’s statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Statements.lean#L23-L28) also includes the upper bound. [The proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Main.lean#L35-L50) chooses a different group count. The two lower bounds below concern each polynomial separately, so their disagreement under permutations does not affect the conclusion.

## Parameters and input distribution

Use $m=n-⌈n^{0.99}⌉$, $d=D-3$, $R=(m\log_2 m)^{1/(D-1)}$, $B=2^k$ and $p=1/(10(10k)^d)$.

| Witness | Groups $r$ | Width $k$ | Group threshold $ℓ$ |
|---|---|---|---|
| [Paper, Section 11](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/depth.tex#L7-L17) | $500(s+4)$ | $s+3$ | $⌈50k/\log_2 r⌉$ |
| [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/GreaterDepth.lean#L97-L127) | $⌈R⌉$ | $⌊R/(4000(D-1))⌋$ | $50k/\log_2 r$ |

For each value of $r$, the [paper’s groups and pairs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/prelim.tex#L24-L29) and the [formal definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Definitions.lean#L60-L76) agree after shifting the indices by one. Each coefficient multiplies a pair of group parities from the same block. This lets us apply the same correlation estimate separately at the two group counts.

The paper maximizes $s$ subject to $p(m/r-1)≥2ℓ$. The [group length estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/GreaterDepth.lean#L46-L73) gives the same inequality for Lean. Both choices have $r≥500(k+1)$ eventually. For the second, $500k≤R/(8(D-1))$. Also $B≥16$, $ℓ≥25$ and $r\exp(-ℓ/4)≤1/8$ eventually since $k$ grows proportionally to $r$ at fixed depth.

Assume a counterexample circuit with $S≤B/8$ gates and uniform error at most $1/(4B)$. Allow [free signs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Definitions.lean#L28-L32) on AND and OR gates. Choose all coefficients and all unused input bits independently and uniformly. This includes the holes in [Lean’s sparse layout](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Explicit.lean#L21-L49). The layout fits eventually since $r=O(\sqrt{m\log m})$ and $r⌈r^{0.9}⌉=o(n^{0.99})$. Fix those bits by [substitution](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Circuits.lean#L103-L111). This leaves at most $S$ gates.

On the remaining $m$ variables, [choose the free set](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Switching.lean#L31-L35) independently with probability $p$ per position and choose uniform fixed bits. Fill free positions using a fresh uniform $m$-bit string. For every fixed free set this produces uniform original data bits. Averaging the restricted error over **all** choices, including the unused bits, therefore gives exactly the original error.

## A simultaneous choice

| Bad event | Probability at most | Reason |
|---|---|---|
| Coefficients fail the needed simultaneous correlation estimate | $1/8$ | [Almost all forms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Parities.lean#L44-L49) defeat narrow CNFs and [each such form](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Parities.lean#L149-L154) defeats wide CNFs. The exceptional fraction tends to zero. |
| A group keeps at most $ℓ$ positions | $1/8$ | The [disjoint groups](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Parities.lean#L190-L197) each keep at least $2ℓ$ in expectation. The [failure bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/GreaterDepth.lean#L19-L26) is $r\exp(-ℓ/4)$. |
| Some wire through depth $D-2$ fails to become a depth-$k$ decision tree | $1/16$ | Conditional on every choice of coefficients and padding, the [joint switching bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Switching.lean#L154-L168) is $S/(2B)$. [Use all such wires as outputs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Cover.lean#L196-L211) in one network. |
| Restricted error exceeds $1/(2B)$ | $1/2$ | The mean error is at most $1/(4B)$. |

These probabilities sum to at most $13/16$. They need no independence. Fix an outcome avoiding all four events. The [wide correlation guarantee](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Parities.lean#L37-L42) now bounds the absolute signed expectation on **every** width-$k$ CNF by $2^{-r/500}≤1/(2B)$. It permits arbitrary fixed parity offsets. The empty CNF gives each true output class mass at least $(1-1/(2B))/2$.

## Counting the errors inside the cover

The [top two layers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Cover.lean#L27-L58) express one predicted output class $U$ as a union of signed wire events, each implying $U$ and each a conjunction of signed conditions on the switched wires. Each such condition is a width-$k$ CNF by excluding the rejecting paths of the decision tree. Their conjunction is still a width-$k$ CNF.

Let $T$ be the corresponding true class. For any covering event $E$, the false positives in $E$ have mass at most $1/(2B)$. The absolute signed expectation on $E$ is $|\Pr(E)-2\Pr(E\setminus T)|$. Consequently

$$\Pr(E) ≤ 1/(2B)+2\Pr(E\setminus T) ≤ 3/(2B).$$

A nonempty signed input or constant event has mass at least $1/2$, so none contributes. The [remaining wires](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Cover.lean#L62-L71) supply at most two events per gate, even counting both signs. Thus

$$\Pr(T) ≤ 1/(2B) + 2S\cdot3/(2B) ≤ 1/32 + 3/8 < 31/64 ≤ \Pr(T).$$

This contradiction also applies to a distribution of circuits with the same gate and depth bounds and worst-case error at most $1/(4B)$. Averaging over the random choice would give a deterministic circuit with at most that uniform error.

## Reproduction and scope

Run `sh replay.sh` in this directory with Lean 4.34.1 and Std. The [runner](replay.sh) rejects placeholders and warnings, and compares [four axiom reports](expected.log).

[Errors.lean](Errors.lean) checks the joint choice, the loss from false positives, the exclusion of literals and the covering inequality using natural counts. In the joint choice, a sample includes all fixed bits and the free set. The probabilities are rational, so repeating samples by a common denominator represents their law. Each restricted cube is counted using all $N=2^m$ fresh strings, including repetitions on ignored coordinates. Cost is $2B$ times that sample’s number of errors.

The source comparisons, asymptotics, distribution argument and translation from circuits to covering events are written proofs. The Lean file checks the finite implications given their hypotheses. It does not rebuild the upstream circuit theorems. This recheck adds no new issue number.
