# Note 178 · The general proof's machine misses the faster bound even on empty graphs

Give the general graph algorithm two graphs on 1,024 vertices, both with **no edges**. The correct answer is yes, since the identity map preserves every adjacency. The input qualifies for the bounded-degree result, which promises polynomial time on this family. Yet the machine built by the general proof takes **more than $2^{102}$ Turing machine steps** on this pair. The cost arises before its graph solver starts. The general construction exceeds every polynomial on a sequence of these inputs.

This strengthens [finding 13](../../FINDINGS.md). The [paper][intro] describes a string algorithm that gets faster on a restricted class. The [Lean account][scope] discloses that the restricted solver takes an extra parameter and uses a different test. We can now show that replacing the restricted machine with the one constructed for the general theorem would actually **fail the required time bound**. This matters even for the graph corollaries, where the output is just a Boolean. No oversized output, invalid input or modification of the general construction is needed.

## What the proof makes the machine do

1. For the [general string theorem and graph corollary][general] the time parameter is $T=n^{\lfloor\log_2 n\rfloor}$. The [restricted proofs][restricted] use $n^{\lfloor\log_2 d\rfloor}$. For graphs they compute $d$ as the larger of two and the first graph's maximum degree. Thus for our graphs their parameter is $n$.
2. The [conversion from a padded solver][conversion] uses the [reverse implication][iff] of a general equivalence. The [search][search] starts at zero, tests for **equality** with $T$ and increments by one. It hands the solver the entire pair of original input and counter. The counter is [unary][unary]. Its [tree has $2T+1$ nodes][size].
3. A slow term could in principle be optimized away before execution. We checked the [actual compiler][compiler]. The [sequential composition][compose] reaches the start of the solver with the whole pair on the main stack. If the original input tree has $s$ nodes, the stack then has exactly $s+2T+2$ bits. It started empty and [grows by at most one bit per step][growth]. At this point the stack machine is still running. Its [simulator][sim] takes two Turing machine steps per stack step. Any halting time therefore satisfies

$$
t>2(s+2T+2).
$$

For $n=1024$ the general parameter is $2^{100}$. The numerical lower bound follows from the machine model. We did not run a computation of that length. The [independent size calculation](sizes.py) counts 2,155,880,453 input bits for the graphs. The [log](sizes.log) also records the smaller example of two constant strings, which uses 2,105,351 input bits at the same $n$.

## Why this rules out every fixed polynomial

The [faster specification][speed] with the [formal time convention][model] allows $(s+n+1)^c$ steps on two empty graphs for one constant $c$, where $s$ is the encoded bit length. The adjacency tables include the indices, so we counted them. In the [original encoding][graphs], $s+n+1\le(n+2)^5$. Take $n=2^{10c+2}$. Then

$$
(s+n+1)^c\le(n+2)^{5c}\le n^{10c}<n^{\lfloor\log_2 n\rfloor}.
$$

This is an explicit counterexample for **each** proposed exponent. Any larger $n$ with $\lfloor\log_2 n\rfloor>10c$ also works. The same padding cost occurs for the unrestricted string solver. Give it an empty list of generators and two strings whose letters are all the empty bit string. The group contains only the identity, so it belongs to $\Gamma_2$ and there is exactly one isomorphism. Its input also satisfies $s+n+1\le(n+2)^5$. Supplying the parameter two to the restricted solver adds only a constant to the encoding. That constant can be absorbed by increasing the polynomial exponent.

## What this changes

* **The general construction cannot serve as the faster one unchanged.** Even if padding were free, a [separate family of string inputs](Probe.md) forces the proof's first group test to represent $n^{\Theta(\log n)}$ permutations on instances with a unique answer and a restricted bound of $n^{O(\log\log n)}$.
* **The two theorem statements still stand.** They permit different machines. The restricted graph proof uses the smaller parameter. The paper's Algorithm 11.6 uses a different branching test. Neither is refuted by these examples. There is also a [separate route to one algorithm](README.md) using additional group theory.
* **What Lean checked here.** [Padding.lean](Padding.lean) proves a lower bound for every implementation satisfying the indicated initialization, test, update and simulation contracts. It also constructs a machine that returns the required answer given any total padded solver. [Empty.lean](Empty.lean) imports the upstream graph and string definitions. It checks both input bounds, verifies the empty graph’s maximum degree and proves that the specified strings have exactly one isomorphism in a group belonging to $\Gamma_2$. It proves the two families of missed deadlines and the 1,024-vertex graph example. The connection to the specific calls in the general proof is by source inspection. Lean's existence statements do not single out a unique executable. We did not rebuild the full isomorphism proof.

## Replay

For the two input lengths we used the [table encoding][tables]. Each index $i$ takes $2i+1$ nodes and a pair adds one node. A table of $n$ empty letters or false entries occupies $n^2+3n+1$ nodes, including the terminal leaf. Nesting tables gives $2n^3+8n^2+8n+5$ nodes for the graph pair and $2n^2+8n+7$ for the strings with an empty generator list. The script checks these counts directly through $n=1024$ and tests both polynomial comparisons for exponents zero through 100.

Use Lean 4.34.1 with the pinned shared modules, Mathlib and GraphIsomorphism.Definitions on LEAN_PATH. Build the audit module in a temporary directory and compare the [machine](Padding.log) and [input](Empty.log) logs.

~~~sh
set -eo pipefail
python3 -B sizes.py | diff -u sizes.log -
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -o "$out/Padding.olean" Padding.lean | diff -u Padding.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Empty.lean | diff -u Empty.log -
~~~

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/intro.tex#L16-L42
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/README.md#L51-L54
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L28-L43
[restricted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L64-L86
[conversion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/InputOutput.lean#L92-L98
[iff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/Time.lean#L112-L132
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/Time.lean#L35-L89
[unary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L119-L126
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Calculus/Loop.lean#L40-L44
[compiler]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/Terms.lean#L175-L191
[compose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Machine/Compile.lean#L133-L145
[growth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/Commands.lean#L29-L39
[sim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/StackMachine.lean#L136-L148
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L30
[speed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L53-L60
[graphs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L50-L58
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L165-L180
