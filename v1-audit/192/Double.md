# Note 192 · Does Theorem 1.1 rely on a stronger word equation than Theorem 1.2 provides?

**The stated projection suffices, even for the stricter decision problem.** The [paper][paper] derives undecidability from the polynomial representation of word lengths. The [formal statement][formal] of Theorem 1.2 promises that each variable occurs **at most** once per side. In [the proof][proof], the authors use a construction that gives **exactly** one occurrence per side, even for variables mentioned by the constraints. Could the undecidability result depend on this extra guarantee?

We proved the implication in [Lean](Implication.lean). Our replay takes the [polynomial representation theorem][dprm] proved upstream as an explicit premise. The argument works even if we know only that each polynomial of positive arity has a suitable regular equation over **two letters**. The implication needs no algorithm to construct the equation, so the size of the [variable numbers](../../note-192/Names.md) cannot affect it. Computability remains part of Theorem 1.2 itself.

## Why one equation is enough

Take the set of program numbers that halt on input zero. By the polynomial representation theorem, membership of $n$ is equivalent to the existence of a natural zero with first coordinate $n$ for a **single fixed polynomial**. Theorem 1.2 gives one regular equation with constraints whose first word lengths are exactly that set. Both directions matter. A spurious word solution could otherwise put a nonhalting program in the set.

This argument also works over any alphabet with at least two letters, even for the [fixed-equation statements][fixed] which assume no numbering of the alphabet. Embed the binary letters and leave the variables alone. To recover a binary solution from one using other letters, send the two chosen letters back and all other letters to one of them. The same map acts on both sides, preserves every word length and fixes the constants after the round trip. The [Lean proof](Bridge.lean) establishes equality of the entire sets of first lengths.

For the ordinary decision problem, keep that equation and prepend the constraint $-\lvert X_0\rvert+n=0$. The map from $n$ to the input is primitive recursive under the [actual numbering][number]. We proved this directly with Mathlib. Every image satisfies the [promise][promise], so a partial algorithm that works only on promised inputs would still decide halting. This proof needs no change to the word equation.

## Getting exactly one occurrence on each side

Here is a separate argument for the stronger claim. Start from **any** regular equation $L=R$ with its affine constraints. Write $F$ for renaming each variable $i$ to $2i$. Write $G$ for renaming it to $2i+1$ if it occurs on both sides and to $2i$ otherwise. Leave all letters alone. Form

$$
F(L)\,G(R)=F(R)\,G(L),\qquad |F(L)|=|F(R)|.
$$

Keep the original constraints with names changed by $F$. The new length equality is [affine][length]. Each one-sided variable now occurs once per side. A shared variable gives two different names, each occurring once per side. A variable mentioned only by the constraints can be [prefixed once to both sides][pad]. Its identical contributions cancel, including when its word is empty.

* **Forward.** Give both names $2i,2i+1$ the old word for $i$. The two blocks match separately.
* **Reverse.** Cancel the common prefix. The length constraint forces the first blocks to end at the same position, so they match. Read the words at even indices. They solve the original equation and every original constraint. The odd words need not equal the even ones.

This preserves all original solutions under projection. In particular, the name 0 still occurs and its set of lengths stays the same. We apply the transformation once to the fixed equation, before the input $n$ is known. The variable part of the decision problem is still just a single integer. The [original construction][gadget] already gives strict regularity and needs no such conversion.

**Why the cut matters.** The equation $Xa=Xaa$ is impossible by length. Without the added length equality our conversion would give $XaYaa=XaaYa$, solved for every $X$ by the empty word $Y$. This example tests our conversion. The paper enforces its own boundaries. An [exhaustive small check](strict_check.py) of 3,969 binary equations and 1,105,293 expanded assignments recovered exactly the original 11,183 projected solutions with the cut. Removing it gave 21,544 extra projections across 1,506 equations [within the tested bounds](strict_check.log).

## What was replayed

| Check | Result |
| --- | --- |
| [Implication from the statement](Implication.lean) | With polynomial representation and the exact statement of Theorem 1.2, Lean proves both decision results. The proof compiles before any multiplication or reduction module is imported. |
| [Implication from the construction](Apply.lean) | With polynomial representation as the sole remaining premise, Lean proves the same two conclusions. This branch replays the [multiplication proof][multiply] and [exact polynomial projection][project] over the binary alphabet. |
| [Input encoding](Terms.md) | A second mathematical argument specializes the polynomial before applying the computable reduction. It checks the risk of losing coefficients when exponent lists coincide. |

The [trace](Trace.log) prints both theorem types, both intermediate predicates, selected dependencies and 54 axiom reports. Only standard Lean axioms occur. The lists track constants reached in proof values within the WordEquations namespace. The ordinary implication from a fixed equation uses neither the doubling argument nor padding. The stronger implication uses both.

**Scope.** This replay takes the [Davis–Putnam–Robinson–Matiyasevich result][dprm] as a theorem argument. Upstream [proves it][shared]. We did not rebuild that proof or [the general computability proof][computable] here. The [collector](collect.py) groups declarations from 17 pinned files, including the statements and the definitions of the promise. For the finite-set sum it imports the underlying encoding and [the required sorting lemmas][sorted] in place of the broader time-complexity library. No original decision theorem is imported. The [trace check](Trace.lean) rejects accidental imports of the original main decision result, polynomial representation result or algorithm proof.

With Python 3.10+, Lean 4.34.1 and an absolute LEAN_PATH for the [pinned Mathlib][lake] and dependencies, run the following from this directory. The [script](replay.sh) rebuilds in a temporary directory, treats Lean warnings as errors, and compares the Lean and both Python transcripts.

```sh
sh replay.sh /path/to/crypto-notes
```

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L11-L23
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L20-L42
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L31-L40
[dprm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L26-L29
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L44-L54
[number]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L93-L109
[promise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Partrec.lean#L14-L22
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L46-L55
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Substitution.lean#L110-L137
[gadget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Gadgets.lean#L129-L169
[multiply]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L170-L181
[project]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L71-L91
[shared]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Diophantine.lean#L8-L17
[computable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction/Computable.lean#L71-L76
[sorted]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Calculus/Coded.lean#L5-L27
[lake]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L5-L13
