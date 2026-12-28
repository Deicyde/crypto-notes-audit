# Note 178 · One machine for both string isomorphism bounds

**The missing implication in our [earlier check](../guess178/README.md) holds.** [Audit178.common](Joint.lean) constructs a single deterministic Turing machine in Lean, given the two mathematical assumptions of Theorem 1.3. It takes the original string input alone. For every applicable group parameter it meets the faster bound and returns the full set of isomorphisms in the specified format. This closes a proof obligation in our proposed modification of the recursion.

## What this changes for finding 13

The [paper][intro] says the same algorithm is faster on the restricted groups. It also [explicitly discloses][disclose] that the Lean machine for Theorem 1.3 receives the parameter. The formal statements of [Theorem 1.1][general] and [Theorem 1.3][restricted] each permit a separate machine. The proof terms select the same output expression on the underlying instance [in the general case][proof1] and [in the restricted case][proof3]. Agreement about output leaves the running time open.

We keep [finding 13](../../theorem-examples/README.md#note-178--a-general-solver-can-print-an-unnecessarily-long-answer) as a disclosed distinction. The [padding cost](../../v1-audit/178/Padding.md) and the [first group test](../../v1-audit/178/Probe.md) still apply to the original construction. The remedy here changes the computation. It also differs from the exact [algorithm in the paper][algorithm] invoked in the [restricted proof][degree]. The paper branches on Cameron group structure. Following the [Lean implementation][choice], our variant tests group order first, then checks the structure it needs if that test fails. A trial is allowed to stop without an answer.

## Exactly what Lean checks

Assume Schreier and Grohe–Neuen–Schweitzer. The latter [implies Cameron][cameron]. Theorem 1.1 by itself has the weaker premises Schreier and Cameron. For the joint result Lean chooses **one machine and one exponent before it sees either the input or the parameter**.

Write $I$ for an [encoded input][input], $n$ for its number of points, and $L$ for its code length. The input specifies the generators and both strings. There is no field for $d$.

* On every $I$, the machine outputs the prescribed description within $(L+n^{\lfloor\log_2 n\rfloor}+1)^C$ steps.
* For every $d\ge 2$ such that the generated group belongs to $\Gamma_d$, that very run finishes within $(L+n^{\lfloor\log_2 d\rfloor}+1)^C$ steps. The [source equivalence][factors] relates this class to the composition factors in the paper.
* The [description decodes][solution] to **all** group elements taking the first string to the second. It can report an empty set. That is a successful answer, distinct from a failed trial.

These are the source's [Turing machine bounds][machine], including the input length. The [paper][intro] assumes polynomial input length. The check keeps $n=0,1$ and does not require $d\le n$. This is an existence proof for valid inputs. It does not extract an executable or identify the fastest parameter.

## How an unsuccessful guess is handled

A solver proved correct only on promised inputs could return a plausible wrong answer on a smaller guess. Stopping at the first such answer would be unsound. The key addition is a proof about **every** guess.

1. [Probe.lean](Probe.lean) bounds the search on the invariant set of blocks without assuming the desired structure exists. [Steps.lean](Steps.lean) checks a candidate frame before using it. With more than one part it also checks the order of the action on the parts. Success gives the original next-step certificate. Failure proves the group did not meet the [sufficient condition][sufficient] for that trial. The machine never tests group membership in $\Gamma_d$.
2. [Giant.lean](Giant.lean) replaces one use of the [global thickness bound][giant]. Each part lies inside the union certified by the step, whose size is at most the trial parameter $D$. [Resources.lean](Resources.lean) retains the [original query limit][resources] $\min(D,n)+4$. It covers $D$ because the budget search caps $D$ at $\max(2,n)$.
3. [Dispatch.lean](Dispatch.lean), [Node.lean](Node.lean) and [Recursion.lean](Recursion.lean) keep the [recursive prices and initial call][running]. A failed check can request the exact node answer from a proof oracle. Its question encodes just the current instance, since the solution is independent of the recursion chain. The [previous sketch](../guess178/README.md) included the chain and used a slightly larger query limit.
4. [Solver.lean](Solver.lean) supplies the missing computation to the [trial compiler](../guess178/Joint.lean). The actual trial runs with an **empty answer table**. By the [oracle contract][oracle], it either returns the exact result or asks a permitted question. The [trial](../guess178/Guard.lean) abandons the attempt on any question and never receives a reply. A sufficient guess permits no questions.
5. The [budget search](../guess178/Budget.lean) picks the largest affordable guess. By the time the budget reaches $n^{\lfloor\log_2 d\rfloor}$ for any qualifying $d$, a sufficient guess is affordable. The [degree bound][cap] ensures there is always one at the cap. [Joint.lean](Joint.lean) derives both bounds with the same output, machine and exponent.

## Replay

Use a full audit checkout and a clean source checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. With Lean 4.34.1 and absolute paths, run

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build $(python3 -I -B "$AUDIT/audit-dec27/joint178/bundle.py" "$SOURCE" Alg178 --imports) \
  Shared.Complexity.Machines.Time Shared.Complexity.PolyTime.Calculus.MoreNumbers
lake env sh "$AUDIT/audit-dec27/joint178/replay.sh" "$SOURCE"
~~~

The [runner](replay.sh) uses a fresh output directory. [bundle.py](bundle.py) reads 95 upstream graph modules from the pinned commit in dependency order, hoists imports and closes file-local sections. It rebuilds those bodies in three batches, with upstream linters disabled. [merge.py](merge.py) reloads the ten [earlier checks](../guess178/expected.log). [assemble.py](assemble.py) combines the nine new files. The runner rejects proof placeholders in the comparisons, treats warnings as errors and compares the axiom reports with the saved logs. See the [22 expected reports](expected.log) and [fresh replay](verified.log). The mathematical hypotheses of the joint theorem remain explicit arguments.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/intro.tex#L12-L31
[disclose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/intro.tex#L40-L42
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L17-L21
[restricted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L43-L51
[proof1]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L28-L35
[proof3]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L64-L73
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/luks.tex#L60-L72
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/degree.tex#L15-L20
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Choice.lean#L79-L97
[cameron]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L155-L158
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L21-L48
[factors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/CompositionFactors.lean#L11-L26
[solution]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/InputOutput.lean#L48-L55
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L30
[giant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/OneNode.lean#L210-L226
[resources]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Algorithms.lean#L63-L69
[running]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L77-L150
[oracle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Oracles/Definitions.lean#L28-L57
[cap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L133-L138
[sufficient]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Tame.lean#L149-L163
