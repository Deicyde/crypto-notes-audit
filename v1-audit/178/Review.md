# Note 178 · A valid frame can still exceed the budget

**Finding 13 remains a difference in what the formal statements guarantee.** The [paper][paper] says the same algorithm is faster on certain groups. It also discloses that the restricted Lean machine receives the parameter $d$. The [general][general] and [restricted][restricted] statements each quantify over a solver. The [earlier example](Probe.md) shows why the general proof recipe cannot simply inherit the faster analysis.

I rechecked the [modified recursion](../../audit-dec27/guess178/README.md). Its written argument for one machine survives. In particular, it checks the cost of a proposed decomposition *after* verifying its structure. The family below shows why this matters. A real trial on an input with a unique solution finds a valid decomposition, yet **every** valid decomposition exceeds the allowed branching cost. The modified solver correctly retries. Neither main existence theorem is refuted.

## A trial that reaches the second check

Fix the integer $c\ge 2$ used in the [section bounds][tame]. Take any even $r\ge 2^{24c+247}$ and let $n=8^r$. The points are words of length $r$ over eight symbols. The group $G=S_8^r\rtimes S_r$ independently permutes the symbols at each position and permutes positions. Adjacent transpositions within each alphabet and among positions give $O(r)$ generator tables. Give each word its distinct $3r$-bit label, then move the labels by swapping two symbols at the first position. This [input][input] has polynomial length and exactly one isomorphism. It belongs to [$\Gamma_r$][gamma] by projecting first onto $S_r$, then on the successive kernels onto each $S_8$ embedded in $S_r$.

The action is transitive and primitive. If an invariant equivalence identifies distinct words, choose a position where they differ. A transposition there fixes the first word and moves the second to an adjacent word. Hence two adjacent words are equivalent. The group is transitive on adjacent pairs, and changing one symbol at a time connects the whole set. Thus the equivalence is universal. The [initial orbit and singleton partition](Probe.md#why-the-first-test-is-reached) therefore reach the [primitive order test][choice] on the original action.

At unary budget $b=n^3$, the [largest affordable guess](../../audit-dec27/guess178/Budget.lean) is $D=15$, since $\lfloor\log_2 D\rfloor=3$ throughout $8\le D\le15$. All earlier eligible budgets give $D\le7$. For every such guess up to and including 15, the small-group branch fails, since

$$
|G|=(8!)^r r! > (r/2)^{r/2}
   \ge 2^{(123+12c)r} > 15^{3cr}
   \ge D^{c\lfloor\log_2 n\rfloor}.
$$

No earlier trial can produce a frame. Every [part has at least eight stars][eight] and [at most $D$][frame]. At 15, however, a [naming][naming] exists with $(k,j,r)=(8,1,r)$. Name each word by its singleton symbols. Independent symbol permutations supply all the required even permutations. The [triple search][search] now succeeds. For instance, the all-zero word and its two changes to 1 and 2 at the first position form a fork. Its [frame][fork] groups the eight sets of words with a fixed symbol at a given position into one part per position.

## Could another frame be cheaper?

Let an arbitrary verified frame have $t$ parts. The [values condition][frame] implies $t\le\lfloor\log_2 n\rfloor=3r$. Let $K$ be the kernel of the action on the parts and $P$ its image. Each member of $K$ permutes the stars inside each part. These permutations determine the member uniquely, since fixing all stars fixes each word by the separation condition, and the original action is faithful. Consequently

$$
|K|\le (15!)^t \le 2^{41t}\le 2^{123r},
\qquad
|P|=|G|/|K|>2^{12cr}\ge 15^{c(t-1)}.
$$

This rules out one part, whose image would have order one. For two or more parts it contradicts the *specific numerical hypothesis* of [the product step][product]. Searching longer for a different frame cannot help. This concerns the stated branching rule and gives no lower bound for other algorithms. The sequential [budget search][budget] using the written trial reaches this rejection. It need not stay stuck, since $D=r$ already suffices for the group promise. The argument concerns this recipe, without assuming every machine satisfying an existential time bound follows it.

## Why one machine is still possible

* On a good trial [tameness][tame] applies to sections, including the [induced action on the parts][parts] of **any** verified frame. It gives exactly the missing order bound. [Grohe–Neuen–Schweitzer][gns] supplies a single constant for every promised parameter. Schreier is also used. The original general theorem assumes Schreier and Cameron, and [Grohe–Neuen–Schweitzer implies Cameron][cameron].
* On other trials, a failed check must allow the trial to decline. The [oracle definition][oracle] quantifies over the empty answer table too. [Guard.lean](../../audit-dec27/guess178/Guard.lean) uses only that table. A returned description must be exact, while an unanswered request ends the trial. Good trials permit no request. No group test or oracle replies are supplied to the machine. A proved empty coset is a successful answer.
* The [one-part case][size] already bounds the whole part by $D$. This can replace the [use of thickness][deduce] in the query bound. The [query solver][answers] at $D+4$ fits the [time comparison][comparison] because $D+4\le(n+2)^3$ and $D+4\le(D+2)^3$ under the cap $D\le\max(2,n)$.
* [Joint.lean](../../audit-dec27/guess178/Joint.lean) obtains one machine and exponent **before** quantifying over $I,d$. The machine receives only $I$. Its cost is at most $(\operatorname{codeLength}(I)+n^{\lfloor\log_2 d\rfloor}+1)^C$ whenever $d\ge2$ and $G\in\Gamma_d$. The [degree bound][degree] makes the cap sufficient, including when $n=0,1$. The paper assumes polynomial input length.

**What remains unverified in Lean.** The joint lemma assumes one guarded computation for *all* eligible input and budget pairs. The pinned [recursion][running] and [node proof][node] still require the unconditional bounds. The replacement of these proofs and the instantiation of that lemma are written arguments. Neither this review nor the interface checks time the paper’s exact Algorithm 11.6. The [independent least-parameter argument](README.md) is also available.

## Reproduction

Run these commands in this directory.

~~~sh
python3 -B frames.py
lean +leanprover/lean4:v4.34.1 -j1 -DwarningAsError=true -DrelaxedAutoImplicit=false -DautoImplicit=false GuardSize.lean
~~~

[Python](frames.py) reconstructs the triple orbit, distances, stars and parts for $r=1,2,3$ and checks their agreement with the coordinate description. The [small cases](frames.log) test recognition only. [Lean](GuardSize.lean) checks the order contradiction from the stated size and kernel bounds for arbitrary parameters ([output](GuardSize.log)). The group construction, reachability and recursion review are written arguments. The three prior interface files and [recorded log](../../audit-dec27/guess178/expected.log) matched the earlier local verification copies byte for byte. This review did not rebuild them or the full note.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/intro.tex#L16-L42
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L17-L21
[restricted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L42-L51
[tame]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Definitions.lean#L25-L34
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L20-L49
[gamma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L60-L65
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Choice.lean#L62-L97
[eight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Definitions.lean#L76-L83
[frame]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Frames.lean#L19-L32
[naming]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Naming.lean#L27-L37
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Recognition.lean#L51-L83
[fork]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Forks.lean#L18-L37
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Steps.lean#L177-L187
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/Time.lean#L60-L99
[parts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Choice.lean#L47-L59
[gns]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Tame.lean#L149-L163
[cameron]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L155-L158
[oracle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Oracles/Definitions.lean#L23-L59
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Steps.lean#L29-L49
[deduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/OneNode.lean#L209-L226
[answers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Halving/Recurrence.lean#L106-L115
[comparison]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Algorithms.lean#L38-L56
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L133-L137
[running]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L75-L135
[node]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/OneNode.lean#L265-L290
