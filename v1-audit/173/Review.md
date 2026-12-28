# Note 173 · Can the extra clauses change either side of the separation?

**No. For each positive $k,n$ and every $d$, the two inputs admit exactly the same refutation sizes in Lean’s list calculus. They also admit defenders for exactly the same budgets.** This includes the parameters used to prove [Theorem 1.2][main]. The [difference in clause counts](Growth.md) can still grow without bound.

Here “two inputs” means Lean’s structured formula and a version obtained by allowing only the [paper’s inner table indices][tables] at every round. We hold all other encoding decisions fixed, including clause identifiers, the order of literal positions and the splitting of long clauses. [Finding 93](README.md) describes the discrepancy.

## A map has to work again after the next lift

At one round, an extra color variable occurs in no clause. At two rounds it has its own chain of clauses. Erasing unused variables only at the end misses the earlier ones.

The [audit proof](Transfers.lean) uses a map on variables and a map on clause identifiers. For every source clause and each of its three positions, changing the variable name and keeping the sign must give precisely that position of the target clause. Both maps may identify distinct objects.

1. **One lift.** In the [table lookup][lift], positions zero and $q$ select the actual endpoint tables. The proof `kept` checks all six clause constructors. Every literal uses an allowed variable. Restricting the variable type therefore leaves the clauses well defined. The restricted type includes into the original one. In the reverse direction send every discarded variable to row zero, color zero of the root. There is such a bit since $q>0$ and the row count is positive.
2. **Earlier rounds.** Given maps on the old input, carry a variable chain to the corresponding variable chain and a clause chain to the image clause at the same literal position. Keep the direction, link, rows, color and split piece unchanged. At the first link the old sign determines whether to negate a value. This is why merely preserving the variable in that position would be insufficient. `Hom.onClause` checks all positions with their signs. Thus even a chain introduced for a previously discarded variable has somewhere to go.
3. **The actual parameters.** Start with identity maps on the same ordering principle. Extend both maps at each lift, composing with the restriction or inclusion from step one. [The generator][rounds] uses $h=8n$, $D=kh$, then $d$ lifts with $(q,M)=(Dh,2^{14}D)$ and one with $(k,2^{14}k)$. The proof `named` covers the entire schedule, including $d=0$.

## Refutations go forward

Send every formula in every proof line through the variable map. [The renaming rules][rename] require that each input clause be sent to an input clause. The stronger [numbering relation][names] also asks for injectivity, but the underlying inference lemma does not use it. A cut still has opposite principal formulas. Every entry of a list is retained even if two entries become equal. The empty line, depth restrictions, bottom fan-in and [symbol count][size] all survive. Applying the two maps separately proves `exactSizes` for every candidate size, with either depth restriction.

In the [paper’s calculus][sets] repeated elements of a set can coalesce. The same argument gives nonincrease in each direction, hence equal minima within that calculus. The [separate comparison of sets and lists](../../audit-dec27/clauses173/README.md) addresses the cost of switching calculi.

## Defenders go backward

A [defender][def] may keep a collection of claims while answering questions about formulas. Sending a collection forward can make it contradictory. In the [one-round example](witness.log) choose two of the 88 unused bits, set one true and the other false, and use all formulas true under this satisfying assignment as the sole claim set. This answers every question consistently. The fold identifies both bits with the same root bit, so the direct image claims both a literal and its negation.

Instead, given a map from $A$ to $B$, take a list of formulas on $A$ and rename it over $B$. Ask for the defender on $B$ for that list. Whenever it can show $Y$, let the defender on $A$ show **all formulas whose images belong to $Y$**.

* Renaming commutes with negation, so no opposite answers can appear. The original start gives a start.
* Rename the kept and asked lists with repeats intact. Their total length does not change. Pulling the resulting answers back keeps every commitment.
* A disjunction on the chosen list or in the bottom class stays eligible. A witness in its image list comes from an original entry. When its negation is claimed, every original entry has an excluded image.
* Each image clause has a literal whose negation is unclaimed. The source literal in that slot has the same protection.

This proves equivalence for **every** depth, bottom width, list budget and memory budget. In particular, [the main proof][use] uses $(d+1,k,2\cdot2^n,4n)$. To apply the argument to its numbered input, compose the inclusion with the numbering. For refutations in the other direction, invert the numbering on its range and use a fixed root bit elsewhere. The membership equivalence suffices even if a clause is printed repeatedly.

## Reproduction and limits

Lean checked the structured maps, exact size equivalences, defender equivalence and the application to both proof fields of the numbered input. The last result, `fromNumbered`, assumes the original `Separates` statement. It keeps the original numerical size bound $|\tau|^c$. All ten [axiom reports](Check.log) use only the usual Lean axioms. The comparison with the text and the set argument above are written proofs. The checks concern proof sizes and the defender property. The separate [input size and construction time argument](README.md#size-and-uniformity) is still needed to express the polynomial upper bound in terms of the smaller input.

Set `SOURCE` and `AUDIT` to absolute paths of the pinned source and audit checkouts. Run the build in a disposable source checkout. The [assembler](assemble.py) reads four pinned modules in dependency order, narrows the Mathlib imports, adds selected source declarations and appends the audit proofs. We used cached compiled dependencies with Lean 4.34.1. This was a focused check, with no full upstream rebuild.

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake build Shared.ProofSystems.CNF Shared.ProofSystems.Derivation.Basic
out=$(mktemp -d)
p="$AUDIT/v1-audit/173"
python3 -B "$p/assemble.py" "$SOURCE" > "$out/Check.lean"
lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false "$out/Check.lean" > "$out/Check.log"
diff -u "$p/Check.log" "$out/Check.log"
cd "$p"
for name in witness indices growth
do
  python3 -B "$name.py" > "$out/$name.log"
  diff -u "$name.log" "$out/$name.log"
done
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/intro.tex#L25-L31
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lift.tex#L11-L25
[sets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/setup.tex#L13-L27
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/Lift.lean#L15-L85
[rounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/Lift.lean#L88-L107
[rename]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/UpperBound/Expansion.lean#L84-L133
[names]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/ThreeCNF.lean#L28-L48
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/SequentCalculus.lean#L31-L72
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/LowerBound/Defender.lean#L15-L32
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L20-L43
