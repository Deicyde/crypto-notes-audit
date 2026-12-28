# Note 173 · Does the exact lower bound survive the change from sets to lists?

**Yes. Every set-based $\mathrm{LK}_{d,k}$ refutation of the paper's $\tau_{d,k,n}$ still needs at least $2^n$ lines.** This recovers the full symbol bound in [Theorem 1.2][theorems] and even implies the bound on lines plus distinct subformulas in [Proposition 15.4][prop]. [Finding 93](../../v1-audit/173/README.md) stands as a difference in the named formulas. Its variable maps compare proofs *within* each calculus. [Finding 34](../../finding-34/README.md) expressly leaves the comparison *between* calculi open.

## Why the distinction matters

Take the input triples $(p,p,p)$ and $(¬p,¬p,¬p)$. The [paper's sets][sets] are singletons, so cut gives the empty line immediately. [Lean's cut][syntax] requires lists headed by opposite formulas with exactly the same tail. To conclude the empty line both lists must be singletons. The two original triples do not work. The [checked example](Support.lean#L195-L235) rules out **every** original inference of the empty line from those two lists alone. Two explicit weakenings would suffice to remove the repeats.

Even an efficient translation that adds lines could lose the precise $2^n$ bound. Instead, we applied the original [defender][def] directly to proof lines viewed as sets. The argument uses the stronger information in [`Separates.hard`][main]. The final [existential statement][statements] alone only gives a lower bound on symbols in the list calculus.

## What the Lean check proves

[`SetStep`](Support.lean#L103-L140) uses sets for lines, set inclusion for weakening and insertion for the context of cut and the two gate rules. Every context is the support of some finite list. A proof may reuse any earlier line. `SetUse` even allows an earlier subset in place of any required premise, absorbing implicit weakenings. Ordinary set steps satisfy it by reflexivity. If [implicit weakening][sets] also enlarges a conclusion, record just the conclusion before enlargement. It is a subset of the old line and can still serve every later use by inclusion. An empty conclusion remains empty. The helper [`pack_refutation`](Support.lean#L143-L172) picks one list for each line occurrence according to its own inference. A clause keeps the source triple. A gate introduction puts its principal formula first, even when it also belongs to the context. Consumers see only the support. This costs exactly one list per line.

The original [line argument][original] needs two registered formulas per line, its disjunction and the disjunction used to inspect its principal gate. At a cut, if the conclusion is false, every formula in the common context is false. A true member of the first **actual earlier line** must therefore be the cut formula. The second line forces its negation. Asking about these two actual lines avoids registering reordered or contracted copies. The same reasoning works for the disjunction rule. For conjunction the defender first identifies a false child, then we ask about the earlier line supplying that child's premise. Each move keeps and requests at most four formulas in total. The [checked proof](Support.lean#L23-L99) uses the original width bound three for input clauses.

For $d≥0$, $n≥2$ and $1≤k≤n$, [Lemma 15.3][lemma] supplies the defender for $2^{n+1}$ registered formulas, depth parameter $d+1$, bottom fan-in $k$ and memory $4n$. [`set_lines` and `set_symbols`](Support.lean#L173-L193) use exactly those parameters. Fewer than $2^n$ lines fit the registration budget, so each would be accepted, including the impossible empty line. Any charge of at least one per line suffices, including the paper's symbol count.

## Applying the check to the paper

The remaining translations are written arguments.

* **Gates.** Choose one order for each finite disjunction's children. For a conjunction use the order from its dual disjunction, negating the children back. Recursion on depth gives a fixed list encoding commuting with negation, since double negation is the identity. Forgetting order recovers the original sets. This covers empty gates and preserves nesting and the number of bottom inputs. Enumerate the conjunction rule's premises in that order, reusing earlier lines as needed. The inductive classes in the [paper][sets] and [Lean][syntax] agree on those encodings by [monotonicity and the depth inclusions][depth].
* **Names and inputs.** Embed the paper's variables and clause identifiers into the formal construction by [the maps from finding 93](../../v1-audit/173/README.md#why-the-short-proof-still-works), then apply the injective [numbering][rename]. Each paper clause is available with its signed literal positions intact. Membership suffices, regardless of duplicate clause occurrences. This gives the set proof required above, of the same length.
* **Short proofs.** In reverse, map the formal variables back, using any paper variable for extra proof names. Forget order and merge duplicates recursively. Every clause maps to a paper clause, both cut premises still have the same context, and a merged conjunction needs only one premise for each surviving child. Depth, fan-in and symbol count cannot increase. [Proposition 13.3][upper] gives the concrete bound $n^{8428(d+1)}$ before changing the input size convention.

Let $N$ count the paper's variables plus clauses. The [seed][seed] has $2m^2+m$ variables and $m^3+m^2+3m$ clauses, totaling at most $8m^3$, where $n≤m=k(8n)^2≤n^9$. Each preliminary lift multiplies size by at least $n$ and the last lift does not shrink it. Thus $n^{d+1}≤N$. For an explicit upper estimate use the [counts](../../v1-audit/173/Growth.md#exact-counts-for-a-single-lift) with $B=V+3C$, $1≤q≤K$ and $K≥11$. They give

$$
V'≤qK[1+(q+3K+3)B]≤8K^3 B,\qquad C'≤12K^4 B.
$$

Consequently $V'+C'≤60K^4(V+C)≤K^6(V+C)$. [Both row counts][rows] are at most $n^{32}$. After [all $d+1$ lifts][family], $N≤n^{30+192(d+1)}≤n^{222(d+1)}$. Enumerating the genuine indices at each stage and numbering consecutively takes polynomial time in $N$, since every intermediate size is at most $N$, each stage uses fixed nested loops and $d,k,n≤N$. No bounded ratio of the two generated clause counts is required.

This permits $c=8428$ in both size inequalities of Theorem 1.2. For Theorem 1.1 let $N$ now denote the allowed size budget. Take $d≥1$, $N≥2^{cd}$, $n=\lfloor N^{1/(cd)}\rfloor$ and the family with indices $(d-1,n,n)$. The [root estimate and inclusions][root] give $n≥N^{1/(2cd)}$, a proof at depth $d$ of size at most $N^c$, and the lower bound $2^{N^{1/(2cd)}}$ at depth $d-1$. [Theorem 16.1][frege] has a separate Frege argument. The set-line check makes no claim about that proof system.

## Replay

Use Lean 4.34.1 with the [pinned Mathlib setup][setup]. From Note 17 run

```sh
lake env sh /path/to/crypto-notes-audit/audit-dec27/clauses173/replay.sh /path/to/crypto-notes
```

The [extractor](extract.py) takes the original CNF, derivation, calculus, defender interface and line proof from the pinned Git object, narrows imports, drops an unused namespace opening and appends [the new proofs](Support.lean). The [runner](replay.sh) rejects placeholders and warnings and compares [15 axiom reports](expected.log). The check assumes the upstream defender and width hypotheses. It does not rebuild the defender construction, the printer or the full main theorems.

[theorems]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/intro.tex#L13-L31
[sets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/setup.tex#L3-L30
[seed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/setup.tex#L45-L51
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lift.tex#L95-L110
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lower.tex#L47-L74
[syntax]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/SequentCalculus.lean#L19-L72
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/LowerBound/Defender.lean#L15-L32
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L20-L54
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L18-L35
[original]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/LowerBound/Sequent.lean#L52-L107
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/LowerBound.lean#L42-L67
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Sequents.lean#L80-L113
[rename]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/ThreeCNF.lean#L44-L47
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/UpperBound.lean#L98-L107
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering.lean#L42-L52
[root]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L56-L80
[frege]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L95-L118
[setup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/README.md#L80-L109
