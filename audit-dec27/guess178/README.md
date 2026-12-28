# Note 178 · Can the restricted solver discover a sufficient budget?

**Follow-up.** The [complete Lean proof](../joint178/README.md) now supplies the guarded computation assumed in this first comparison. It keeps the original query limit and uses a shorter fallback question. The descriptions of what was checked below refer to the files in this folder.

**Yes, after modifying the recursion.** Under the same two group-theoretic assumptions as [Theorem 1.3][restricted], a single deterministic machine on the original string input can meet the faster bound whenever the group belongs to $\Gamma_d$. The machine need not receive $d$, compute composition factors or decide membership in $\Gamma_d$. It can try a budget, check the step it actually needs and decline to answer if that check fails.

This narrows [finding 13](../../theorem-examples/README.md#note-178--a-general-solver-can-print-an-unnecessarily-long-answer). The [paper][paper] describes one algorithm. The Lean statements allow separate machines, and the paper explicitly says the formal restricted machine receives $d$. In fact the [general proof][general] and [restricted proof][formal] return the same mathematical function on the underlying instance, but the second machine input includes the parameter. [Computing the least parameter](../../v1-audit/178/README.md) is another solution using additional published group algorithms. The argument below uses the machinery in the note itself.

**Scope.** This gives a variant of the proof, with a written reduction and Lean checks of its interfaces. It does not show the [unrestricted construction](../../v1-audit/178/Padding.md) runs faster. The [large intermediate set](../../v1-audit/178/Probe.md) in that construction remains possible. Nor does it establish the timing of the paper’s precise Algorithm 11.6. The joint result uses Schreier and Grohe–Neuen–Schweitzer. The latter [implies Cameron’s theorem][cameron]. The formal Theorem 1.1 by itself assumes only Schreier and Cameron.

## What an unsuccessful guess must guarantee

Let $I$ be a [string input][input], $G$ its group on $n$ points and $2\le D\le\max(2,n)$ a trial parameter. Fix the uniform constant $c$ from [the tame group bound][gns], increasing it to at least two. Call a trial good when [Tame][tame] holds for $(c,D,n,G)$. This property is preserved under [sections and increasing the parameter][mono]. It holds if $G\in\Gamma_D$, and hence always at the cap by [the degree lemma][degree]. Goodness is a proof condition. The algorithm never tests it.

We need a trial returning either the exact description of the isomorphism coset or a request to give up. Every good trial must answer. A bad trial may also answer, but must get the entire coset right. Merely invoking the original machine with an unverified promise would give no such guarantee. The empty coset is a valid result. In the optional output of a trial, outer <code>none</code> means no answer, while <code>some none</code> means a proved empty coset.

## Making each local step safe

Use the [same nodes, prices and initialization][running] with parameter $D$. For the current node with at least two blocks let $B$ be its coarsest blocks, $b=|B|$, and let $P$ be the permutation group induced there.

1. Search for a coarser invariant partition as in [the original choice][choose]. If found, use it. Otherwise $P$ is primitive. When $|P|\le D^{c\lfloor\log_2 b\rfloor}$, take the original small-group branch. These are directly certified steps. The [bounded order test][order] needs no prior bound on the group.
2. In the large primitive case search all triples in $B^3$ using [the frame procedure][search]. Test the resulting candidates with the actual [frame predicate][frame]. Stop with a request if all fail. The promise in the source also supplies invariance during the orbit calculation. On an arbitrary trial the **node itself** already supplies this fact. The orbit of a triple is contained in $B^3$, so both this search and its checks stay polynomial even when no naming exists.
3. A verified frame with one part gives the [giant step][giant]. With $r\ge2$ parts, compute the [induced action on the parts][action] and check that its order is at most $D^{c(r-1)}$. If it is, use [the product step][product]. Otherwise request help. Evaluate this bound only after verifying the frame. Its values condition gives $r\lfloor\log_2 q\rfloor\le\lfloor\log_2 b\rfloor$ for some $q\ge2$, so $r\le\lfloor\log_2 b\rfloor$. All unary order thresholds cost at most $D^{O(\log n)}$.

On a good trial, the [section argument][sections] makes every admitted block action tame. The large primitive alternative then has the required naming and the search succeeds. The group induced on the parts of **any** verified frame is itself a section of the action on the blocks, since fixing every block fixes every star. Its degree is at most $n$. The tame order bound gives exactly the extra check in step 3, as in [the original calculation][parts]. So neither failure can occur on a good trial.

On an arbitrary trial, passing these checks gives the actual branching index and scale decrease, or a certified single giant. The other use of the promise in [the node calculation][deduction] is to bound the size of a part in a query. In the single giant case the only part equals the union of the parts. The [single-giant record][size] already bounds that union by $D$. Use [the query solver][answers] up to $D+4$. Its time allowance fits because $D\le\max(2,n)$, so $(D+4)^{O(\log(D+4))}$ is at most $n^{O(\log D)}$ for $n\ge2$. For a bound valid even at $n=0,1$, apply [the time comparison][comparison] with $k=2$ and both new arguments $D+4$. Indeed $D+4\le(n+2)^3$ and $D+4\le(D+2)^3$. This replaces the thickness argument at that call. All mathematical requirements of the [giant deduction][deduce] are then met, including on a bad trial.

## Why an unanswered trial cannot contaminate a result

The formal cost calculus lets us prove this without inspecting a compiled machine or assuming a run on an invalid input behaves nicely.

* Give each trial a [proof oracle][oracle]. On good trials it allows no questions. Otherwise it allows any question. A question encoding a recursive node has as answer the encoding of that node’s exact solution, at price zero. For a fixed trial, restrict the node type to the valid instance and chain pairs in the recursion rule. The inclusion forgets only a proof. Thus the ordinary pair code identifies the node uniquely and the desired query is already the second component of the recursive input code. Extend the response function arbitrarily on other trees.
* Use [the recursion rule][recurse] with this oracle. Retain the original polynomial bounds on the encodings of nodes and solutions, and the positive prices under the [uniform factor][factor]. These use the valid node invariants, sizes and Schreier, independently of the success of a frame search. Every step certified above makes the original cheaper computation. At a local failure [ask for that node’s solution directly][ask]. This is allowed by the proof of completeness above and costs zero, at most the positive node price minus one. The extra tag used inside recursion is handled by [oracle extension][extend]. The base case with an empty chain is just [the existing comparison of letters][letters].
* Retain the recursive node type and replace the unconditional tame and thickness premise of the node solver by tameness **conditional on goodness**. It is needed only to rule out the request on that branch. Use the local tests to establish the success branch before applying [the original branching and giant computations][steps]. The small-query algorithm in the previous section is available with an arbitrary outer oracle. The [outer recursion and starting call][running] therefore give a single <code>Computes</code> proof for all trials. Use [the final polynomial computation][finish] to map its answer to the same description as in the formal theorem. This fixes a single output function independent of $D$ and the budget, even though a coset can have many descriptions.
* Invoke the resulting attempt on the **empty answer table only**. By [the definition of Leads][oracle], any returned value is the exact result, even when the group fails the promise. The only other possible outcome is a permitted question. A good trial permits none. The empty table contains no oracle information and takes constant space. Thus the actual trial requires no oracle. An attempted question simply means to continue the search.

## One machine, with no hidden advice

Let $D_*(I)$ be the least good parameter, used only in the analysis. Put $T(I)=n^{\lfloor\log_2 D_*(I)\rfloor}$. For a unary budget $b<n$ return no answer. Otherwise take the largest $D\le\max(2,n)$ with $n^{\lfloor\log_2D\rfloor}\le b$. At least 2 fits. The [bounded integer search][greatest] and [capped power comparison][pow] are polynomial in the input and $b$, even for rejected candidates.

On this single input type of pairs $(I,b)$ with $n\le b$, the [time conversion][time] provides all the padding for the trial. The oracle construction is applied **once to that whole type**, so the polynomial and the machine are independent of the guess. At $b=T(I)$ the choice is at least $D_*(I)$, so the trial answers. The [budget theorem][budget] now gives one Turing machine with cost polynomial in the input length and $T(I)$. There is no need to compute $T(I)$. For every $d\ge2$ with $G\in\Gamma_d$ we have $D_*(I)\le d$. Hence the [same machine and exponent][tm] work with time $(\operatorname{codeLength}(I)+n^{\lfloor\log_2 d\rfloor}+1)^C$. Taking $d=\max(2,n)$ also gives the general bound. The prescribed input length assumption gives the paper’s stated growth rates. For $n=0,1$ the cap is two and the same budget argument applies.

### Good trials can go beyond the promise

Consider the cyclic action generated by a cycle of prime length $p>2$. Its least admissible $\Gamma$ parameter is $p$, since an element of order $p$ needs at least $p$ points. Yet the trial at 2 is already good. Every nontrivial section is cyclic of order $p$, and a faithful permutation action of that section needs $b\ge p$ points. Both tame bounds follow from $p\le b\le 2^{2\lfloor\log_2 b\rfloor}$ for $b\ge2$. The trivial sections satisfy both bounds too. So obtaining an answer need not certify membership in the guessed group class.

## Reproduction and scope

With Lean 4.34.1 and absolute checkout paths, run

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build GraphIsomorphism.Oracles.Recursion Shared.Complexity.Machines.Time Shared.Complexity.PolyTime.Calculus.MoreNumbers
lake env sh "$AUDIT/audit-dec27/guess178/replay.sh" "$SOURCE"
~~~

[Guard.lean](Guard.lean) uses the original oracle and computation predicates. It checks the coded reply, charging a failed local step under the extended oracle, branching on a checked condition and extracting a sound partial algorithm with no oracle answers. [Budget.lean](Budget.lean) checks the largest affordable guess, its polynomial-time computation and the conversion of a uniform family of partial answers into an actual time-bounded Turing machine under the source definitions. [Joint.lean](Joint.lean) joins those results. Its `one_machine` assumes one guarded computation for all eligible input and budget pairs. It constructs one machine and exponent **before** quantifying over all inputs and all good parameters. The input tape holds only the original instance. See the [runner](replay.sh) and [dependency reports](expected.log).

The replacement of the local choice and size arguments in the graph recursion and their application to the specific group family are written proofs. The checks apply to those interfaces. They do not compile a modified copy of Algorithm 11.6 or discharge the two original classification hypotheses.

[restricted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L42-L51
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/intro.tex#L16-L42
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L28-L35
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L64-L73
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L20-L49
[gns]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Tame.lean#L149-L163
[tame]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Definitions.lean#L25-L33
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Tame.lean#L21-L30
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L133-L137
[cameron]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Groups/Gamma.lean#L155-L158
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Steps.lean#L29-L49
[comparison]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Algorithms.lean#L38-L56
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Oracles/Rules.lean#L88-L94
[tm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L30
[running]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L75-L135
[choose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Choice.lean#L61-L98
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PermGroups/SmallIndex.lean#L30-L39
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Recognition.lean#L51-L83
[frame]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Frames.lean#L19-L32
[giant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Steps.lean#L205-L214
[action]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PermGroups/Homomorphisms.lean#L105-L112
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Steps.lean#L177-L201
[sections]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L122-L133
[parts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Choice.lean#L37-L60
[deduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/OneNode.lean#L209-L226
[answers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Halving/Recurrence.lean#L106-L115
[deduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Deduction/Main.lean#L92-L111
[oracle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Oracles/Definitions.lean#L23-L59
[recurse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Oracles/Recursion.lean#L229-L261
[factor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L20-L39
[ask]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Oracles/Recursion.lean#L214-L227
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Oracles/Rules.lean#L40-L55
[letters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/Main.lean#L139-L150
[steps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Luks/OneNode.lean#L244-L290
[greatest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Calculus/MoreNumbers.lean#L45-L49
[pow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Calculus/Nat.lean#L110-L120
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Algorithms.lean#L20-L36
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/Time.lean#L91-L99
