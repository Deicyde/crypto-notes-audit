# Note 192 · Why disjoint pairs cannot copy a length in a separate equation

**A fresh strictly regular equation appended to the unchanged tautology $UVW=UVW$ cannot impose $|U|=|V|=|W|$ through disjoint pairs of length equalities.** If there is any solution, there are solutions with $U$ arbitrarily long and strictly longer than at least one of $V,W$. This rules out preserving the projection onto the three original lengths even if their contents may change. It concerns a specific way of adding constraints, as in [the earlier compiler](../../note-192/Equalities.md) and [two-run reduction](../../note-192/TwoRuns.md). It says nothing about the decidability of general instances with disjoint pairs.

The [paper][paper] discusses systems with pairwise length equalities. The [formal undecidability statement][statement] imposes no matching condition. Here we use the source [strict regularity predicate][strict] and [system semantics][system] with one equation. Every occurring variable appears exactly once per side. The graph of length equalities may contain repeated edges in either direction and loops. Each name has at most one **distinct other** neighbor. Equivalently, each connected component has at most two names.

## One variable can grow independently

Take a solution over any nonempty alphabet. Freeze all words except one occurring variable $X$. With $P,Q,R,S$ the substituted contexts, the equation reads

$$P X Q=R X S.$$

If $|P|<|R|$, comparison of prefixes gives $R=PT$ with $T$ nonempty. Cancelling $P$ gives $XQ=TXS$. Prepending any power $T^k$ to $X$ preserves this identity. Exchange the sides when $|P|>|R|$. For equal prefix lengths, $P=R$ and $Q=S$, so any word works. Choose one letter for $T$ in that case.

Thus from every solution and every $k\ge0$ we can change only $X$, replacing it by $T^kX$ with

$$|T|=\max(1,\ \bigl||P|-|R|\bigr|).$$

If no length equality involves $X$, even arbitrarily many constraints on the other variables stay true. In particular there is no satisfiable gadget that forces two distinct variables to have equal length while leaving even one of them outside all its length equalities.

## A pair in the same order

Suppose $X,Y$ are matched only to each other and occur in the same relative order on the two sides. Compute both periods in the initial solution. Increase the length of $X$ by any multiple of their least common multiple. The substituted prefixes before $Y$ either both gain this amount or both stay the same. The period for $Y$ is unchanged. Now increase its length by exactly the same amount, using its new contexts, keeping every other word fixed.

This includes a pair between distinct components concatenated in the same order, with each variable confined to its component. No delimiter is required. If the components are separately balanced for every substitution, [splitting the concatenation][concat] preserves each component equation too. The order condition matters. In the [earlier two-marker test](../../note-192/Equalities.md), each matched pair has reversed order and its common length is forced once the other pair is fixed.

## The obstruction for an appended equation

Let $D$ be any strictly regular equation using fresh names. Append it to $UVW=UVW$, retaining the original three names and adjoining any matching of length equalities. Cancelling the common substituted prefix leaves $D$ and the matching. Fix any solution and any threshold larger than the initial lengths of $V$ and $W$.

* If $U$ has no other neighbor, increase its length past the threshold.
* Otherwise let its unique neighbor be $J$. Ignoring the pair for the moment, lengthen $J$ past the threshold by the one-variable argument in $D$. If $J$ is absent from $D$, simply choose a sufficiently long word. Set $U$ to the new word for $J$.

All equalities hold again because no other distinct neighbor meets either changed name. At least one of $V,W$ has kept its old word. This is already enough for the contradiction. In fact only $U$ has to be absent from $D$. A compilation that rewrites the original equation, or only preserves the yes/no answer to the whole input, need not satisfy this projection requirement.

## Replay

[Pump.lean](Pump.lean) contains verbatim source fragments including the [substitution definitions][strict], [equal-length constraints][system] and [basic substitution lemmas][subst], under the source's CC0 option. The file imports Std. `Port.powers` and `freePowers` prove the explicit iteration, `unbounded` and `noCopy` give the free-variable obstruction, `pumpPair` and `pairStepPos` prove the common-multiple claim, and `blackBox` checks the actual prefixed equation with all matching cases. The last theorem works from any solution, with no assumption that it starts at length zero.

Run `sh pump.sh /absolute/path/to/crypto-notes` here with elan for Lean 4.34.1 and Python 3. Omitting the path skips only comparison with the upstream files. [pump.py](pump.py) checks the copied fragments and independently exercises binary substitutions and all 26 matchings on five names. The script compares [35 Lean reports](pump.log) and [finite counts](finite-pump.log) with their recorded values. [Combined output](pump-verified.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L23-L28
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L50-L58
[strict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L10-L53
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L85-L93
[subst]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L7-L28
[concat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L82-L100
