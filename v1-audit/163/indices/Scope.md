# Which promise does Appendix B.1 have to meet?

**The paper and Lean use different maps. Theorem 1.1 survives the comparison.** The [equal counts in the paper][source] concern the fixed-width **source**. Neither [Theorem 1.1][paper] nor [Appendix B.1][appendix] imposes a maximum variable number relative to the clause count on the variable-length **target**. The [formalization section][scope] describes a version of the reduction and points to the [explicit strengthening in the Lean README][difference].

## Can the same text have another witness?

Yes in principle for an arbitrary format, so rejecting one formula alone need not reject its text. For the [project's DIMACS writer][dimacs] the first header settles the question. The [two fields][writer] are decimal numerals delimited by a space and a newline, with one byte per character. Any witness for the same text must have exactly those two counts, including the first witness of a pair.

For example, use two copies of $(z_0\lor z_0\lor z_0)$ on one side and replace the second copy by $(\neg z_0\lor\neg z_0\lor\neg z_0)$ on the other. Either order is a promised input. With the paper's indices as printed numbers, both resulting headers read `p cnf 112 38`. Although only 13 different names occur, the first field is the **largest** name. Every [formal 3-SAT or xSAT witness][targets] would require $112\le38$. No different clause parsing or choice of pair boundary can help. This would violate the [first reduction condition][source] if one substituted Lean's stronger target into the printed argument. Plain SAT has no such condition on its two counts.

## What the theorem actually uses

Write $m=2^\lambda$. Lean chooses the [first base power $P$ strictly above $6m+1$][offset], uses zero-based internal names and [cycles through the source][blocks] for $P$ blocks. It proves the [exact counts][counts] $P+6m+1$ and $19P$, giving `p cnf 113 1900` in the example. The extra blocks change neither answer. The [local text proof][local] accounts for their positions and both header fields. The [single and paired encodings][enc] supply the required witnesses for each side.

The [formal statement][statement] quantifies over all formats with a common space exponent for each time exponent. The [proof of Theorem 1.1][main] invokes those encodings directly. A solver for a broader promise that agrees on these inputs would also solve this restricted one, with the same costs. The [earlier argument about local reductions](../../../audit-dec27/word163/README.md) already uses Lean's clause construction. The [dense numbering check](../../../audit-dec27/dense163/README.md) asks for extra conditions beyond either theorem.

[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/model.tex#L32-L45
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/intro.tex#L14-L18
[appendix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/appendices.tex#L21-L29
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/tex/lean.tex#L3-L5
[difference]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/README.md#L44-L48
[dimacs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L62-L79
[writer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L26-L42
[targets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/Formulas.lean#L44-L58
[offset]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings.lean#L85-L101
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings/DistinctVariables.lean#L10-L28
[counts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings/DistinctVariables.lean#L69-L83
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings.lean#L111-L145
[enc]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Encodings.lean#L149-L172
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Statements.lean#L11-L20
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Main.lean#L33-L61
