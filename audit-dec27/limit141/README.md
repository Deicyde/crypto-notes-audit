# Note 141 · A sharp prime cutoff for binary Taylor languages

**The square-root cutoff suffices for all binary languages in Theorem 1.2.** Keep the paper's level and all three equations in the [fixing test][test]. For any $d\ge2$, any finite nonempty domain of size at most $d$, any Taylor language of arity at most two, any $k\ge\texttt{levelBound}(d,2)$ and every instance $I$, the [Lean result](Proof.lean#L180-L198) gives

$$
\texttt{Accepts}\ k\ (\max(2,\lfloor\sqrt d\rfloor))\ I
\quad\Longleftrightarrow\quad
\texttt{HasSolution}\ I.
$$

For example, on up to eight values the field with two elements suffices. At nine values the field with three elements becomes indispensable too. More generally, for $d\ge4$ [the upper bound](Proof.lean#L200-L230) allows **any** set of primes containing every $p$ with $p^2\le d$. The [earlier lower bound](../binary141/README.md) requires each of those primes, even with all the others present, for one fixed binary language per omitted prime and instances that may grow with $k$. Together these resolve the general binary case left open in that report. The [paper][paper] and its [formal statement][statement] keep all primes up to $d$. Both remain valid.

The maximum with 2 retains a nonempty test list when $d=2,3$. A literal empty list of linear tests makes the deletion condition vacuous. For example, two conflicting unary pins on a Boolean variable have no solution, but their empty partial assignment survives. Both pins are preserved by majority. This package proves the displayed cutoff for those two domain bounds and the arbitrary-set theorem for $d\ge4$. It makes no change to the [higher-arity result](../primes141/README.md).

## Why the small domains suffice

Separate the original domain bound $d$ from the test cutoff $b\ge2$. The [induction](Proof.lean#L21-L156) keeps the original height measure, level losses, term arity and group-order estimates indexed by $d$. It replaces the prime cutoff only in stability and its consequences. There are two main points to check.

1. **Powers never enlarge a recursive domain or a scope.** The [Taylor retraction][retract] uses an image of the input domain and the set of distinct variables in each constraint. The [minimal-counterexample argument][induction] gives a closed subdirect family. Every variable value is represented, and the supported assignments on each scope are closed under the current idempotent operation. The two [voting][votes] cases restrict individual domains. A [unary retraction][image] keeps the same scopes. In the [auxiliary instance of unary maps][maps], each new variable $(v,a)$ still takes values in a subalgebra of $A_v$. A constraint on $C$ applied to a tuple $y$ has scope $\{(v,y_v):v\in C\}$, of size at most $|C|$. The [paper][mapspaper] uses the same construction. Products in the proof build [images of supported families][stable] and term operations. No recursive instance treats a whole power as a new variable domain.
2. **Only the last affine branch needs its own prime.** As in the [source][branch], a failed invertibility condition produces a smaller instance of unary maps. Otherwise a $p$-affine quotient $S$ has the property that all terms invertible on $S$ are invertible on every actual domain $A_v$. If $p\le b$, [Covered.lean](Covered.lean) uses the original [Proposition 5.9 proof][covered] verbatim with separate size and test parameters. It requests the table only for $p$. If $p>b$, coverage gives $d<p^2$. Here the argument below uses only three-variable extension once the closed subdirect family is available. The source derives that extension from [stability][extend] using the field of size two.

## What happens at an omitted prime

The [original term][term] $m$ realizes $x-y+z$ on $S$. On an actual domain $A$ we only need $m(a,a,b)=b$ and the fact that $x\mapsto m(x,a,b)$ belongs to the source's [translation group][group], a $p$-group. This avoids assuming $A$ itself is a vector space.

Take any nonempty closed subset $C\subseteq A$. For $a,b\in C$, that permutation sends $a$ to $b$ and maps $C$ into itself. Finiteness gives equality. Thus $C$ is a single orbit under its setwise stabilizer in the translation group. Its cardinality is a power of $p$. This also applies to $A$, so $|A|<p^2$ leaves only $1$ or $p$ values. Every proper nonempty closed subset is therefore a singleton. [Terminal.lean](Terminal.lean) checks this argument with the upstream translations and invertibility hypotheses.

Given a value $a$ at variable $u$, take all values at $v$ paired with it in the family on $\{u,v\}$. This set is nonempty by subdirectness and extension. It is closed by coordinatewise closure and idempotence at $u$. Thus it is either a singleton or the full domain at $v$.

Build an assignment one variable at a time, maintaining support on each pair already assigned. If every old value allows every value of the new variable, choose any. Otherwise one old variable $u$ forces a single new value. For any other old variable $v$, extend the supported pair on $\{u,v\}$ to the three-variable scope. The extension must take that forced value and so proves compatibility with $v$. All pairs remain supported. This suffices for every constraint because its scope has size at most two. [Glue.lean](Glue.lean) includes the diagonal, singleton and empty scopes, so repeated variables and nullary constraints are covered.

## Exact ring criterion for binary languages

Fix $d\ge4$ and any collection of commutative rings with identity. At every level from the displayed bound onwards, the algorithm testing that collection solves all binary Taylor languages on at most $d$ values **if and only if for every prime $p$ with $p^2\le d$ some chosen ring has $p\cdot 1$ as a nonunit**. If this fails, no level works uniformly.

* [Sufficiency](BinaryRings.lean#L98-L112) is unconditional in Lean. Reuse the [ring projection](../rings141/Projection.lean#L6-L29) and [transfer argument](../rings141/Family.lean#L5-L54) at $\lfloor\sqrt d\rfloor$. For each required prime use an additive map to $\mathbb F_p$ carrying $1$ to $1$, obtained from the quotient by $pR$. This preserves the fixing and marginal equations as well as the required zeros. Each prime can use its own ring. All transfers apply to the same nonempty surviving family. Conversely, every solution supplies integer witnesses that work in every ring.
* [Necessity](BinaryRings.lean#L114-L139) in Lean takes the explicit `BinaryWitnesses` premise. The [earlier construction](../binary141/README.md#why-four-times-the-level-suffices) supplies it by a written argument with separate Lean checks. For each $p^2\le d$ it gives an unsatisfiable binary instance at each attempted level whose common family passes every ring where $p$ is a unit. If coverage fails for $p$, the chosen rings are a subset of those rings. The same nonempty family passes all their tests against itself, contradicting uniform correctness. The [subsequent paired-variable construction](../pair141/README.md) proves this exact premise and both directions of the criterion in Lean.

## Verification and scope

[Proof.lean](Proof.lean) finishes the induction using the upstream [change to a four-argument Taylor operation][siggers] and [numerical level][main]. It imports the original language, instance, stability, solution and acceptance definitions. For arbitrary prime sets, `Selected` changes only the predicate selecting primes. The proof passes a single surviving family to the smaller set of tests. In the reverse direction, a solution gives simultaneous witnesses over the integers. No run-time interpretation is claimed for an infinite set of tests.

[assemble.py](assemble.py) reconstructs both CC0 1.0 adaptations from the pinned source, including the new final statements. [replay.sh](replay.sh) compares them byte for byte with the supplied Lean files, checks the two excerpts against the sibling ring audit, compiles all five audit modules from scratch with warnings fatal, and compares 31 axiom reports against [expected.log](expected.log). The [second run](verified.log) uses the same pinned dependency build. The earlier lower bound and the conflicting-pin illustration are separate written arguments.

With Lean 4.34.1 and absolute paths to a clean source checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9` and this audit, run

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build TractableCSP.Multisorted TractableCSP.AffineCase TractableCSP.TaylorAlgebras \
  TractableCSP.Votes TractableCSP.UnaryPolymorphism TractableCSP.Induction.Retraction \
  TractableCSP.Languages TractableCSP.Statements TractableCSP.Siggers
lake env sh "$AUDIT/audit-dec27/limit141/replay.sh" "$SOURCE"
~~~

[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L17-L38
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L42-L62
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L17-L35
[retract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Languages.lean#L17-L37
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction.lean#L54-L87
[votes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Votes.lean#L135-L227
[image]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction/Retraction.lean#L46-L61
[maps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/UnaryPolymorphism.lean#L18-L86
[mapspaper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/retract.tex#L12-L23
[stable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/StableFamilies.lean#L63-L126
[branch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction.lean#L110-L131
[covered]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/AffineCase.lean#L193-L239
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/StableFamilies.lean#L21-L47
[term]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/AffineCase.lean#L58-L78
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/AffineCase.lean#L139-L169
[siggers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Siggers.lean#L178-L191
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L24-L58
