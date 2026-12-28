# Note 209 · Could the field or probability model hide a failure of Theorem 1.2?

**No. A counterexample in any of the stated models would already exist with rational polynomial coefficients and a rational error threshold.** We proved the equivalence in [Lean](Transfer.lean) without invoking the OR lower bound in either direction. We also checked the [original proof][main], which does use the lower bound.

The [paper][paper] quantifies over fields of characteristic zero. The [formal statements][statements] give both a bound on the least degree of a finite law and a bound for a polynomial drawn from any probability space. The latter even permits degree violations on a null set. The required inequality in all cases is

$$
d\ \ge\ \ell\log_2(2n/\ell)/3300,\qquad
\ell=\log_2(1/\varepsilon),\qquad 2^{-n}\le\varepsilon\le1/3.
$$

## What the checked implications use

1. **General probability space to finite law.** The [original reduction][hull] replaces each error event by a measurable superset of equal outer measure. It chooses a degree-compliant representative for each positive-probability pattern of memberships in these sets. This can decrease errors. The finite-law lower bound therefore implies the general one.
2. **Finite law to general space.** Give the space of polynomials the discrete measurable structure and use the law's probability measure. The [attained degree][minimum] holds almost surely. Every nonzero vector with coordinates zero or one is the image of a nonzero Boolean vector. Thus the separate origin and nonzero-input tests cover exactly the same points. The general lower bound implies the finite one.
3. **Field to field.** For any Boolean function and any nonnegative error, the least degree is identical in every characteristic-zero field. Take a rational linear functional on the original field mapping one to one. Applying it coefficient by coefficient to the multilinear expansion keeps all correct zero and one values on the cube. Embed the resulting rational coefficients in the second field. The degree cannot increase. Interchanging the fields gives equality. This proof uses one fixed functional. The [original support argument][support] needs exact preservation of a nonzero set and uses a different construction.
4. **Rational to real error.** If the inequality fails at $\varepsilon<1/3$, continuity keeps the displayed expression strictly larger than the same degree for some rational $q$ just **above** $\varepsilon$. The same law is admissible at $q$ by [monotonicity][mono]. At $1/3$ no approximation is required. Only the expression on the right needs to be continuous. The integer minimum can jump.

The [trace](Transfer.log) checks that neither equivalence reaches the original lower-bound proof or its many-scale argument. The rational reduction uses [a numerical log estimate][log]. The formal equivalence keeps real-valued probability weights. A [separate finite-dimensional argument](Rational.md) gives rational weights at the optimum as well. None of these implications alone proves the numerical lower bound.

## Checks at the boundaries

* [Outer probabilities](Measure.md) of every union of errors can be preserved exactly. The probability of two errors occurring together can change by $1/3$ on just two bits. The proof only needs individual error bounds.
* [The first drop in degree](Rational.md) occurs at exactly $5/16$ on three bits and $2/585$ on ten. The [general construction](Carry.md) and the lower estimate together place this error at $2^{-n}(\log n)^{1+o(1)}$. Thus even multiplying $2^{-n}$ by a fixed constant still requires degree $n-1$ for sufficiently large $n$.
* [Fixing one polynomial](Fixing.md) costs a factor approaching $1.5$ in the worst case. On the input distribution used in the proof, the total support bound can be reduced from $7\varepsilon/4$ to $13\varepsilon/8$.
* The [proof of Corollary 1.3](Corollary.md) still depends on the general OR theorem after replacing all four asymptotic estimates.

## Reproduction and scope

Run `sh replay.sh /path/to/crypto-notes` with Lean 4.34.1 and an absolute `LEAN_PATH` for the pinned Mathlib dependencies. The [replay script](replay.sh) uses the [same combined dependencies](Corollary.md#reproduction-and-scope) as the corollary check. [inputs.py](inputs.py) extracts the declarations and proofs from lines 7–11, 23 and 59–113 of [Sanity.lean][sanity] and lines 8–10, 17–23 and 73 of [Main.lean][entry]. The generated file followed by the audit proof has SHA-256 `ac01a8c07749724c4daf0ab82e6aa498e84cd4b411bba575e04a8bffa14fd2ac`.

Repeated compilations with cached imports produced identical transcripts. The ten axiom reports list only standard Lean axioms. The trace follows the proof values of declarations in the two combined modules and stops at the imported libraries. The script requests fresh imports. This run did not rebuild the complete upstream project. The separate estimates and examples linked above have written arguments and executable finite checks.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L9-L30
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L21-L36
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Main.lean#L14-L23
[hull]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Sanity.lean#L87-L113
[minimum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Background/ProbabilisticDegree.lean#L39-L44
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Background/ProbabilisticDegree.lean#L56-L59
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Facts.lean#L167-L185
[log]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/LowerBound.lean#L77-L82
[sanity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Sanity.lean#L7-L113
[entry]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Main.lean#L8-L73
