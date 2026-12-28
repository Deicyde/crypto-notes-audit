# Note 209 · Does the proof bound the minimum at every sufficiently large size?

**Yes.** The [paper][paper] takes a minimum over Boolean functions depending on every input. The [formal statement][claim] bounds every such function from below and produces one such function for the upper bound at the **same** input length. There are finitely many functions. The witness makes the set nonempty and the [degree minimum][degree] is attained. The paper [sets constant error to one third][error], exactly the value in Lean.

We checked the [original proof][main] and proved the identical proposition again in [Lean](Threshold.lean), replacing all four [eventual estimates][limits] by a single explicit threshold. This rules out a gap due to rounding, an empty class of witnesses, or different subsequences of lengths on the two sides. The general lower bound still depends on the OR theorem.

## A sufficient threshold

Write $L=\log_2 n$, $M=\log_2 L$ and $d$ for the degree at error one third. For every integer $n\ge2$ the new proof establishes

$$
\sqrt L\le42000(10+M)d \quad\text{for every eligible function},\qquad
d\le99\sqrt L \quad\text{for some eligible function}.
$$

* Two inputs with different answers each have success probability at least $2/3$. Some polynomial succeeds on both, so $d\ge1$. In the [finite lower bound][combine] take $s=\lfloor L\rfloor+1$ and $t=\lfloor\log_2(256s)\rfloor+1$. These choices give **strict** coverage even at exact powers of two. Since $s\le2L$ and $t\le10+M$, the bound $21000t(d+1)$ suffices.
* For $n\ge64$ put $k=\lfloor L\rfloor$ and $r=\lfloor\sqrt k\rfloor+1$. Then $2r\le k$, by inspection for $6\le k<9$ and by $2(u+1)\le u^2$ for $u\ge3$. Thus $r2^r<n\le2^{r^2}$. The [addressing lemma][address] supplies a function of degree at most $49r+1$. For smaller $n$ use exact OR of degree at most 63.

For any $\delta>0$, it suffices that $M\ge10$ and $\delta^2 M\ge1{,}344{,}000$. Indeed, $\ln 2\ge1/2$ and $e^x\ge 1+x$ give

$$
L^\delta\ge(\delta M/4)^2\ge84000 M\ge42000(10+M)\ge99.
$$

Consequently the minimum lies between $L^{1/2-\delta}$ and $L^{1/2+\delta}$. Both inequalities hold with the same threshold over every characteristic-zero field. This is a sufficient bound and is extremely large. The final step specializes to the reals and uses only that the iterated logarithm tends to infinity.

## Which earlier steps matter?

The [proof trace](Threshold.log) follows constants in proof values through the audit file and the bundled note, stopping at imported library modules. It checks that the four eventual estimates occur in the original proof and none occur in the replacement. Both use the same finite bounds. The trace records use in a particular proof and cannot establish that a lemma is logically necessary.

* [Few sensitive blocks](Few.md). A separate counting argument works at the original error rate and reduces the exponent in the variable count from $432(d+1)$ to $4d$. Applied to the actual addressing family it gives a lower bound of order $\sqrt{\log n}$ without the OR theorem.
* [Many sensitive blocks](Many.md). On a family that forces the chosen reduction, a random set of masks almost never handles the entire cube at once. Each fixed input has small error, which is all the proof uses. Both lower-bound proofs here still reach the many-scale argument through the general OR bound. See the [earlier round checks](README.md).
* [Addressing](Address.md). Even an unassigned position matters. A separate construction covers all $n\ge2$ over every field with degree at most $6\sqrt L$. This sharper constant is a written result, independent of the Lean proof of the bound with 99.

## Reproduction and scope

Run `sh replay.sh /path/to/crypto-notes` in this directory with Lean 4.34.1 and an absolute `LEAN_PATH` for the pinned Mathlib dependencies. The [script](replay.sh) checks the Lean transcript and all three Python transcripts. [bundle.py](bundle.py) reads the pinned Git objects, places the bodies of 68 dependency files in sections after a common Mathlib import and appends lines 8–15, 25–58 and 73 of the entry file. The generated file has SHA-256 `da7caac5b3a9c836ded9a78a2ffeb9076f2cc6a39c7418d13bedd6d2db2d0bf1`.

The local run reused compiled Mathlib and import snapshots. The script requests fresh imports. All eleven axiom reports contain only standard Lean axioms. This check covers the selected entry points in a combined build. It does not test every original module boundary or independently formalize the three separate written arguments.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L34-L38
[error]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L17-L18
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L29-L42
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L55-L60
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Main.lean#L47-L48
[combine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction.lean#L34-L49
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction.lean#L52-L87
[address]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Addressing.lean#L79-L94
