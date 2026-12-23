# Note 173 · The depth allowance really depends on the rules

**Theorem 16.1 survives the audit. A stronger reading is false.** Pick the contradictory inputs once and keep the theorem’s input-size bounds. There is no fixed number of extra layers that makes short proofs possible for every complete Frege system while keeping shallower proofs exponentially long. This already fails for systems with **eight rules and at most two premises per rule**.

For a concrete example, two such systems suffice to rule out a common allowance of one or two layers. If an input needs a million symbols at depth $d\ge1$ in the first system, the same input still needs at least a million symbols at depth $d+2$ in the second. The longest rule in either uses at most 54 symbols, including premises.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/lower.tex#L90-L110), [README](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/README.md#L43-L45) and [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L47-L53) allow the extra depth to depend on the rules. The [formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L95-L118) uses the same inputs for all systems. Our [Lean certificate](Certificate.lean#L1437-L1495) proves the impossibility above. It also finds the exact transition on those inputs for an explicit class of complete systems.

## Where the transition occurs

Write $T(d,n)=\tau_{d-1,1,n}$ for the paper's numbered 3-CNF and $N$ for its literal count. We retain the [original construction, running-time guarantee, and bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L20-L44) $n^d\le N\le n^{cd}$ for a fixed $c$. A [complete system](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeComplete.lean#L21-L29) derives every logical consequence within the language of $0$, NOT and binary OR. Each [proof step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L52-L90) uses an input clause or a substitution instance of a sound rule.

The [checked family theorem](Certificate.lean#L1368-L1409) holds for every $d\ge1$, $n\ge3$ and $h\ge0$. The system $U_h$ has [16 listed rules](Certificate.lean#L1303-L1315), each with at most two premises. Put $m=\max(1,h)$.

| Allowed depth | What happens on the same input $T(d,n)$ |
|---|---|
| $d+2h$ | Refutations exist. Every one uses more than $2^{n+1}$ distinct binary OR subformulas and more than $2^{n+1}/(10m)$ distinct lines. |
| $d+2h+1$ | Some refutation uses at most $243(10h+2)N^{4c}$ symbols. |

For example $U_0$ crosses from hard to easy between depths $d$ and $d+1$. In $U_5$ that transition is between $d+10$ and $d+11$. For fixed $d,h$, [the lower bound beats every polynomial in $N$](Certificate.lean#L1424-L1434) for arbitrarily large $n$. The finite inequalities hold simultaneously. They need not give a numerical gap for each small $n$ or arbitrarily fast growing $d$.

The [official depth](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/OtherSystems.lean#L36-L44) counts an unbroken run of ORs once. Negation interrupts a run. The lower bounds even allow [pushing negations to the leaves before measuring depth](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeDepth.lean#L21-L53). We count distinct lines and OR subformulas in the original proof syntax, sharing identical subtrees across all lines. This allows arbitrary line lengths in the line bound. It does not allow extra inference rules for naming or replacing arbitrary equivalent formulas.

## Why the bounds hold

**A one-layer simulation.** The [upstream translation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Simulation/Frege.lean#L83-L112) turns a depth-$d$ sequent into a formula of depth at most $d+1$. To rearrange disjunctions it can use [an intermediate implication](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Disjunctions.lean#L38-L75) at depth $d+2$. We keep the five sequent rules and add [nine rules acting directly on disjunctions](Certificate.lean#L364-L480). These 14 rules form a complete system $U$. We [derive the six Shoenfield rules](Certificate.lean#L1189-L1281) and invoke their [upstream completeness proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Shoenfield.lean#L175-L195).

To derive $B$ from $A$ when every disjunct of $A$ belongs to $B$ or equals zero, first derive $(A\vee B)\vee0$. Erase the $A$ part one leaf at a time. Root rearrangements bring a matching leaf in $B$ next to its duplicate for contraction and then restore the tree. Zero leaves can be removed directly. Finish with $B\vee0\Rightarrow B$. For the translated targets $B$, which are zero or headed by OR, all exposed leaves have depth at most $d$. The [six inference cases and simulation](Certificate.lean#L1112-L1188) give a [symbol bound](Certificate.lean#L1283-L1297) of $(3S(6S+2)+3)S(6S+3)\le243 S^4$ for an LK refutation of size $S\ge1$.

**Counting distinct lines.** The [upstream defender](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/LowerBound/Defender.lean#L15-L32) can respect $2^{n+1}$ selected formulas and decide $4n$ questions at once. The [original proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/LowerBound/Frege.lean#L139-L154) selects all subformula occurrences. For each rule, take just the distinct subformulas of its premises and conclusion **before** substitution and then substitute. Even a huge formula replacing one variable costs just one question at that position. The [truth-table induction](Certificate.lean#L856-L951) needs its value and the behavior of the merged top disjunction, never the internal truth table of that replacement. An input clause needs only its root.

Consequently for any sound system whose rules each have at most $q$ distinct subformulas, $1\le q<4n$, a proof with $L$ distinct lines at normalized depth at most $d$ must satisfy $qL>2^{n+1}$. [Keep the earliest occurrence of each line](Certificate.lean#L953-L1009) and otherwise the selected list would fit the budget. The defender would never call any line false, impossible at zero. The [separate gate argument](Certificate.lean#L1025-L1103) budgets just the distinct OR subformulas. Literals and empty disjunctions are already covered. Negation swaps the two signs, and adding conjunctions to the respected set costs nothing since the defender's two gate conditions apply only to disjunctions. [Depth after merging](Certificate.lean#L491-L556) is controlled in both arguments. The upstream [alternation variant](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Variants.lean#L147-L168) addresses sequents.

**Moving the threshold.** Set $W_0(A)=A$ and use

$$
B(X,Y)=\neg(\neg X\vee0)\vee\neg(Y\vee\neg Y),\qquad
W_1(A)=B(A,A),\qquad W_{j+1}(A)=B(W_j(A),0)\quad (j\ge1).
$$

Each $W_h$ preserves truth and adds exactly $2h$ layers under both measures. The first step includes both polarities. Subsequent steps start from an OR and add two alternating layers. Its [size](Certificate.lean#L93-L204) for $h\ge1$ is $3|A|+10h-2$. Wrap every premise and conclusion of a system $F$ in $W_h$, adding the two rules $A\leftrightarrow W_h(A)$, one per direction. Write $F_h$ for this system. [Lifting each old line](Certificate.lean#L207-L319) gives completeness and costs at most $10h+2$ times the original size. Taking $F=U$ proves the upper bound.

For the reverse direction put $F^*=F$ plus the two rules $X\leftrightarrow B(X,Y)$. [Project](Certificate.lean#L583-L764) every exact instance $W_h(A)$ to $A$, removing just one full wrapper. Leave other lines alone. Ordinary wrapped rules become original rules. If the argument to an entry or exit step was itself wrapped, use up to $h$ single steps in $F^*$ to restore or remove that inner wrapper. Each new line is a subformula of the source conclusion. The projection turns depth $d+2h$ into depth $d$ for $d\ge1$, increasing line count and symbols by a factor of at most $m$. Input clauses have depth at most one, so they are preserved. In $U^*$ every rule has at most ten distinct subformulas, hence the table's bounds.

One corollary of these two translations applies to **every CNF**. Take $V=F^*$. Adding the two bridge rules again gives only duplicate rules, so the projection lands back in $V$. For any $d\ge1$, the input is refutable at depth $d$ in $V$ exactly when it is refutable at depth $d+2h$ in $V_h$. Whenever finite, the minimum symbol counts satisfy
$$
s_V(d)/m\ \le\ s_{V_h}(d+2h)\ \le\ (10h+2)s_V(d).
$$
This corollary follows on paper from [lifting](Certificate.lean#L304-L315) and [projection](Certificate.lean#L751-L764) by taking minima.

[The exact boundary](Certificate.lean#L1351-L1366) also addresses vacuous lower bounds. A CNF with no empty clause is refutable in $U_h$ exactly when it is unsatisfiable and the allowed depth is at least $2h+1$. At or below $2h$ the [rules capable of reaching zero](Certificate.lean#L804-L847) would require a wrapped OR premise that exceeds the limit. Above it the [completeness of literal-only LK](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Sanity.lean#L48-L72) supplies a refutation, possibly long.

## Why no common allowance works

Use [Shoenfield's six-rule system](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Shoenfield.lean#L26-L41) for $F$. Both $F_h$ and $F^*$ have eight listed rules with at most $30h+24$ symbols in any rule. If the same family has a depth-$d$ lower bound $2^n$ in $F^*$, projection forces at least $2^n/m$ symbols at depth $d+e$ in $F_h$ whenever $e\le2h$. Fix $d$ beyond both systems' cutoffs and let $n$ grow. This defeats any polynomial upper bound under the theorem's input-size condition. The [formal negation](Certificate.lean#L1464-L1495) even permits separate exponents and cutoffs for the two systems.

This yields a quantitative consequence. If every rule has at most $M\ge24$ symbols, a common allowance for all complete systems with at most eight rules and at most two premises per rule must be at least $2\lfloor(M-24)/30\rfloor+1$. For fixed $M$ some allowance does exist. Rename the placeholder variables of each scheme in order of first appearance. The substitution instances stay the same, and only finitely many systems remain. Take the maximum of their individual allowances in the upstream theorem, keeping its common family. This finite-class argument is a paper deduction.

**Changing the listing does not help.** Finding 34 concerns [the freedom to rename variables or repeat clauses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/ThreeCNF.lean#L44-L47). Even if each system independently chooses *any* such listing of the proposed common 3-CNF for each $d,n$, [the impossibility still holds](Certificate.lean#L1582-L1629). This allows separate sizes within the stated polynomial bound.

The [finite comparison](Certificate.lean#L1522-L1579) needs even less. Map the variables of the upper-bound input to those of the lower-bound input so that each mapped clause occurs there, ignoring the order and multiplicity of its literals. The map may identify variables. [Apply it to every proof line](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Basic.lean#L171-L180). [Clauses remain available and rule substitutions compose](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L52-L90). Depth and symbol counts are unchanged. Projection now applies. For two listings of the same 3-CNF simply send each used variable name to its counterpart.

The [paper's open question](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/reach.tex#L15-L21) permits choosing the inputs for each system separately. Our obstruction compares two systems on a common input, or on inputs connected by the variable map above. For each $U_h$ individually, reindexing the table gives an adjacent separation at every depth at least $2h+1$. The question for an arbitrary individual system remains open here.

## Reproduction

Use a checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9` and the [pinned Lean project](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L813-L816). With its Mathlib dependencies available, set the two absolute paths below and run

```sh
src=/path/to/crypto-notes
audit=/path/to/this/directory
cd "$src/notes/000017-index-of-encryption-and-complexity-notes"
lake build $(python3 -B "$audit/replay.py" "$src" --imports)
lake env python3 -B "$audit/replay.py" "$src" > "$audit/observed.log"
diff -u "$audit/Lean.log" "$audit/observed.log"
python3 -B "$audit/check.py" | diff -u "$audit/check.log" -
```

[The runner](replay.py) combines the 38 upstream modules needed for `DepthHierarchy.Main` in dependency order, hoisting imports and putting each body in its own section. It then checks [the certificate](Certificate.lean) with just that import redirected. This is the route tested for [the Lean log](Lean.log). It reports only standard axioms. With `DepthHierarchy.Main` built normally, `--direct` uses the standard import. The [finite examples](check.py) separately test the small rules and 16,875 wrapper cases against [their log](check.log). These checks concern the propositional Frege result only.
