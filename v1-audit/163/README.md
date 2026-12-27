# Note 163 — A zero-space scan that costs a RAM logarithmic space

**Verdict.** Applying [Appendix B.2’s per-input simulation formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L31-L33) literally to Lean’s space measure fails on arbitrarily long, valid DIMACS 3-SAT instances. A Turing machine can answer the two families below with zero charged work space. Any RAM answering both must use at least $\operatorname{bitlength}(n-69)$ space on each, even with unlimited time. **The SAT lower bound survives.** Lean allows a positive overhead at zero space, and its named Turing machine proof also has an independent route.

## Which convention matters?

The appendix gives time $Ts^k\operatorname{polylog} n$ and space $s^k\operatorname{polylog} n$ for $k\ge1$ “on each input”. It does not specify a minimum charge for Turing machine work tapes. The [paper’s comparison to logarithmic words](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L18-L22) and [guard $s\ge2$ for encoding RAM configurations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L64-L66) concern other statements. Lean [counts nonblank cells and bounds each work-head position by $2^s$ strictly](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L55-L81). With blank tapes and stationary work heads at position 0, $s=0$ is valid. The input head and finite control are free.

If space is charged from 1, for example by counting the initially visited work cell, this objection disappears.

## The RAM itself separates the two formulas

A smaller example removes the ambiguity about Turing machine conventions. The [paper defines RAM space and time directly][model]. Registers start at zero. At space zero all registers must stay zero. Reaching a halt instruction immediately takes zero steps.

Use these four instructions, numbered from zero.

```text
0   read input[register 0] into register 0
1   if register 0 is zero jump to 3
2   halt true
3   halt false
```

For every nonempty input the run takes two steps and answers its first bit. With first bit zero the run uses space zero. With first bit one it uses space one.

Under the appendix's literal per-input multiplier with any $k\ge1$, a simulator would have to take **zero steps** on the first kind of input, even at arbitrarily large lengths. A zero-step answer requires the initial instruction to be a halt. That forces the same answer on every input, contradicting the second kind. Thus the literal condition would exclude even the RAM as a model simulating itself, if the space parameter may be the actual zero usage. Lean explicitly [proves that a RAM simulates itself][reflexive]. Its [formal definition][sim] adds one to both parameters although the comment uses the abbreviated product.

Appendix B.2 is conditional. It never needs to assert that the RAM meets its own transfer hypothesis. This example separates two precise interpretations of that hypothesis. Charging at least one unit of space removes this example. The valid SAT inputs below test the **space** factor separately, allowing the simulator unlimited time.

## An equal-length pair

Let $U$ contain all eight clauses on variables 1, 2 and 3 with all sign patterns, placing `-1 2 3 0` last. Obtain $V$ by replacing just that clause with `1 -2 3 0`. Each assignment falsifies exactly one clause of $U$. The assignment $(1,0,0)$ now satisfies $V$. The duplicate clause in $V$ is allowed by the [three-variable condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L44-L58).

For each $r\ge1$, compare the bodies $V^{r-1}U$ and $V^r$ under the same header `p cnf 3 ` followed by the decimal number $8r$ and a newline. The first is unsatisfiable and the second satisfiable. Both [DIMACS texts](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L28-L42) have $n=8(9+\operatorname{digits}_{10}(8r)+76r)$ bits. Each block takes 76 bytes, including 12 minus signs. The final clause takes nine bytes. Its first character differs at zero-based bit 3 of the byte, since [the printer writes high bits first](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L62-L79) and the bytes are `00101101` and `00110001`. Thus the first difference is at $j=n-72+3=n-69$.

One fixed finite control checks the header syntax, then recognizes zero or more copies of $V$ followed by $U$, or one or more copies of $V$. The promise supplies the correct clause count. It reads the end marker and answers in $n+1$ steps without touching work storage. On any other text it can [jump back to position zero using a blank tape](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L47-L65) and run exhaustive SAT search. This gives a uniform solver with the stated costs on these inputs only.

A fixed [RAM](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L68-L111) has equal initial configurations and sees equal lengths. Its first diverging instruction must read a differing input bit. Even with indirect addressing the index is a register **value**, hence at least $j$ in both runs just before that read. Space $s$ requires every value to be below $2^s$. Consequently each run needs at least $\operatorname{bitlength}(j)$ space. The literal multiplier would allow zero.

## Repair and theorem impact

The [formal simulation hypothesis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L130-L136) uses $(s+1)^k$ and $T+1$. The natural exponent can be zero in Lean, which gives no additional models since increasing it to one can only increase both allowances. For positive budgets the two added ones cost a factor at most $2^{k+1}$. Conversely a simulation guarantee for positive budgets suffices for these Turing machines by rounding both budgets up to at least 1. Halting states are fixed, so increasing the time allowance preserves the answer.

For a concrete upper bound, the [replay](scan.py) compiles the scan to one RAM program. It uses an input index, the constant 1, the read result and a register held at zero. The end marker is 2. The scan takes at most $6(n+1)$ steps and space $\operatorname{bitlength}(n)$, within the repaired budget with polylogarithmic factor $\max(6,\operatorname{bitlength}(n))$. This matches the lower bound to within one bit. For $r=2^h$, both $n-69$ and $n$ lie in $[512r,1024r)$, since $8r$ has at most $h+1$ decimal digits. The match is exact for infinitely many lengths. At $r=431$ the lower bound is 18 and the scan uses 19.

The [RAM theorem and headline](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Main.lean#L49-L61) do not assume this transfer. For the [generic model transfer](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Main.lean#L63-L83), Lean leaves an exponent margin $\delta>0$ and [chooses $\varepsilon=\delta/(k+1)$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/SimulatedByRAM.lean#L11-L34). The extra factor $2^{k+1}$ times the program’s polylogarithm is eventually at most $n^\varepsilon$. The named Turing machine result instead uses [`TM.simulable`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/TuringMachine.lean#L228-L263), whose [process budget](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/SmallSpace.lean#L40-L44) remains positive in this example. No worst-case solver beating [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/intro.tex#L13-L18) follows from the cheap scan.

Run `python3 -B scan.py | diff -u scan.log -` with Python 3.10 or later. The [log](scan.log) checks the sign patterns, six pairs and four fallback cases. The checker stops at entry to the general solver. It tests the finite-control branch and RAM translation, without rebuilding Lean.

## General bound checked in Lean

[The independent proof](Prefix.lean) checks a stronger fact about the [instruction semantics][ram]. If equal-length strings agree below index $j$ and every register during the first run stays below $j$ before step $t$, then all configurations agree through step $t$. No space assumption on the second run is needed. Every read uses a register value, and the only other input instruction returns the common length. Halts persist, so even unequal time bounds cannot give different answers unless $j<2^s$ for the first run. Swap the two runs to obtain the bound on each. The same file checks the four-instruction example's answers and every register through step two, and proves that halting at step zero forces a constant answer.

Run the following with Lean 4.34.1 and a checkout containing the pinned revision.

```sh
python3 -B prefix.py /path/to/crypto-notes | lean +leanprover/lean4:v4.34.1 -j1 --stdin
```

[The extractor](prefix.py) reads the upstream declarations from operands through execution, supplying the natural-number versions of two Mathlib operations in Std. Compare [the axiom reports](Prefix.log). The register values give the claimed support counts by inspection. The general theorem needs only the register-width part of the space definition. The DIMACS encoding, Turing machine construction and transfer to the main result were reviewed by hand.

[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L11-L20
[sim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/OtherModels.lean#L130-L136
[reflexive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Models/SimulatedByRAM.lean#L49-L56
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/RAM.lean#L27-L111
