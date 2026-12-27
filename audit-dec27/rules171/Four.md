# Note 171 · Four symbols per premise is the exact uniform cutoff when conclusions have at most three

**With at most four symbols per premise, both numbered lower bounds hold simultaneously for every system whose conclusions have bounded size. With five, both uniform versions can fail even when every conclusion has at most three symbols.** Here a bound on conclusion size is a single constant fixed in advance. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/intro.tex#L13-L29) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L13-L34) fix the entire system first. Their theorems survive. This is a boundary of a stronger statement, part of the [recheck of finding 83](README.md).

Sizes in this comparison are those of **rule templates before substitution**. Each occurrence of a variable, constant or connective counts as one [symbol](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L29-L42). A rule may have arbitrarily many premises and a system arbitrarily many rules. The size of a refutation counts the [formulas actually written as lines](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L64-L90). A line substituted for a schematic variable may be very large.

## Uniformity below the cutoff

Fix an integer $B\ge 1$. Suppose all rule conclusions have size at most $B$ and each premise has size at most four. There is one finite sound system $F_B$ with the following property. Write $S$ for the number of distinct syntactic subformulas in an original refutation, $L$ for its symbol count and $d$ for the maximum number of alternating layers. The same input admits a refutation in $F_B$ with

* depth at most $d+1$,
* at most $O_B(S^3)$ distinct subformulas,
* at most $O_B(L^4)$ symbols.

In particular the new system depends on neither the input nor the old system. The argument below constructs a proof of existence. It does not require an algorithm for finding a short refutation.

### Reduce one inference to binary clauses

Read a derivation in chronological order. Keep only the first derivation of each line. This retains all premises needed later since [an earlier line may be reused](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L10-L15), and it leaves at most $S$ lines. Copy each input clause as before.

Consider one remaining rule application. Temporarily treat the formula substituted for each schematic variable as an atom. Give identical substituted formulas the same atom, even if they came from different variables. Every one occurs inside an earlier line or the current conclusion, so there are at most $S$ atoms. The resulting schematic inference is sound. An assignment to the atoms induces an assignment to the original rule variables by assigning identified variables the same value. Its instance after substituting the formulas back is unchanged.

A formula with three variable occurrences would need at least two binary connectives, so every premise contains at most two variable occurrences. For each falsifying assignment to its variables, take the disjunction that blocks that assignment. A variable assigned false contributes its positive literal and one assigned true contributes its negative literal. The empty disjunction is false. Each premise is equivalent to the conjunction of at most four such clauses, all of width at most two. This is the truth-table step in [Four.lean](Four.lean), including constant formulas and repetitions.

Write $H$ for the schematic conclusion and $\Gamma$ for all the resulting clauses. For every assignment $\alpha$ to the variables of $H$ that makes it false, let $D_\alpha$ be its blocking clause. The clauses $\Gamma$ together with the unit clauses fixing those variables to $\alpha$ are inconsistent. Otherwise the satisfying assignment would make every premise true and $H$ false.

### A width-two refutation always exists

Start with the inconsistent clauses for one $\alpha$. Close them under swapping two literals, contracting a repeated literal, and resolving two clauses containing opposite literals on the same variable. Keep lists, so both orders of a pair are allowed. A resolution step concatenates the two remaining tails. Each tail has length at most one, so the result again has width at most two.

If the empty clause were absent, assign the atoms one at a time without falsifying any derived clause fully supported on the assigned atoms. If both choices at the next atom fail, each choice falsifies a clause containing the new atom. That clause cannot be tautological. Swap or contract to put the new literal first, with a tail already false on the earlier atoms. The two leading literals have opposite signs, so resolving gives a clause already falsified before the choice. This contradicts the maintained condition. The completed assignment would then satisfy all the initial clauses.

Consequently the empty clause has a derivation. There are at most $1+2S+4S^2$ possible ordered clauses, counting the empty clause. The rules introduce no new literals. Read any derivation tree in postorder and retain the first derivation of each clause, obtaining a sequence of at most that many steps. The lemmas `width`, `used` and `complete` in [Four.lean](Four.lean) verify the width and support invariants and the existence of the derivation. The counting and removal of duplicates are written arguments.

### Turn those steps into fixed Frege rules

For each falsifying $\alpha$, attach the same disjunct $D_\alpha$ to every clause of that derivation. Represent a nonempty clause $C$ by $D_\alpha \lor C$, and represent the empty clause by $D_\alpha$ alone. Perform these inferences schematically, then substitute the original formulas back for their atoms.

1. An initial clause from $\Gamma$ with the added disjunct follows from its original premise. That instantiated premise is already an earlier line.
2. A unit fixing a variable to $\alpha$ with the added disjunct is a tautology. It can be introduced by a rule with no premises.
3. Each swap, contraction and resolution remains sound with the common disjunct. If that disjunct is false the original inference applies, and if it is true the result holds automatically.
4. The end of each such derivation gives $D_\alpha$. Infer $H$ from all its blocking clauses. No premises are needed in this last step if $H$ is a tautology.

All these are instances of a finite list of sound rules. To see this explicitly, put $T=3B+6$. A blocking clause for $H$ has size at most $3B$, a binary clause at most five, and their disjunction at most $T$. The original small premises and the final schematic conclusion also fit. Each inference has at most $\max(2,2^B)$ premises. Rename the variables locally in each inference, retaining equalities between occurrences. A fixed alphabet of $(1+\max(2,2^B))T$ variables suffices. Take $F_B$ to contain every sound rule with these bounds over that alphabet. The original [definition of an inference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L64-L81) permits arbitrary formulas as substitutions. This makes each constructed step an instance of a rule of $F_B$.

### Depth and both size measures

The sole auxiliary lines are disjunctions of signed atoms, or constants. By the source’s [duality and subformula lemmas](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Reduction/Disjuncts.lean#L42-L61), every substituted atom and its negation have depth at most $d$ after pushing down negations. A binary tree of disjunctions adds at most one layer under [the formal depth convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeDepth.lean#L20-L44). The copied lines and final conclusions retain their original depth.

There are at most $2^B$ blocking clauses per inference, so we write at most

$$S\bigl[1+2^B(1+2S+4S^2)\bigr]$$

lines. Each new line adds at most $T$ subformulas outside the original collection. All others lie inside substituted atoms. This gives the cubic bound for distinct subformulas without any restriction on the size of a repeated subtree. Separately, each atom has size at most $L$, so each new line has size at most $TL$. Since $1\le S\le L$, the total size bound follows.

### Apply the original theorems

For [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L13-L20), apply the fixed-system theorem to $F_B$ at exponent $4a+1$ and depth $d+1$. For all sufficiently large $n$, any refutation in the proposed class of size at most $n^a$ and depth at most $d$ would give a refutation in $F_B$ within those budgets. Unsatisfiability of the sample is unchanged. Thus one event of probability tending to one suffices simultaneously for every such system, even one selected after seeing the sample.

For [Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L28-L34), use exponent $3a+1$ and depth $d+1$ with the same width, degree and overlap parameters. A refutation with at most $n^a$ distinct subformulas would violate the fixed-system lower bound for all sufficiently large $n$. This also gives the symbol lower bound because the [number of distinct subformulas never exceeds the symbol count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Depth.lean#L133-L141).

## At five symbols

The [short-premise construction](README.md#why-short-individual-premises-do-not-suffice) uses only conclusions of size one or three. Its system at each $n$ includes the rule for every unsatisfiable sample of $m=n^2$ clauses of width $k=\lfloor \log_2 n\rfloor$, with one fixed identity axiom. The [parameters are admissible with $c=1$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Main.lean#L90-L109). An assignment on natural numbers satisfying the copied clause trees would restrict along `Fin.val` to a satisfying assignment of the original draw. Thus the unsatisfiability hypothesis of [Narrow.lean](Narrow.lean) holds on every unsatisfiable sample. Its depth-two proof has at most $1+12mk^2\le n^4$ symbols eventually. The uniform version of Theorem 1.1 fails with success probability zero.

The **same family** also defeats the uniform version of Theorem 1.2. By [the upstream sparsity estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/RandomFormulas.lean#L187-L194), there is a fixed overlap bound $q$ for which unsatisfiability, overlap at most $q$ and degree at most $2^k(\log_2 n)^4$ hold together with probability tending to one. So for every sufficiently large $n$ at least one such draw exists. Its [width and variable count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/RandomFormulas.lean#L36-L44) qualify with $\varepsilon=1/2$ since $k\ge (\log_2 n)/2$ eventually. Its short proof also has at most $n^4$ distinct subformulas. If a positive $q$ is required, increase it to at least one. Neither result contradicts a theorem with the system fixed across lengths.

The bound on conclusion size is essential. Without it, add the negation of every unsatisfiable possible input CNF as an axiom at that length. Use $x,y\vdash x\land y$ to form the input CNF in a balanced binary tree, then $x,\neg x\vdash 0$. Every premise has size at most two. All lines have depth at most two and the conjunction tree costs $O(mk\log m)$ symbols. Here the axiom conclusions grow with the input length.

## Reproduction and limits

The argument combining these steps is a written proof. [Four.lean](Four.lean) checks the bound on occurrences, truth-table conversion, closure of width-two resolution, guarded semantics, preservation of literals and completeness using the original shared definitions. The fixed Frege system construction, accounting, and applications of the numbered theorems have not been formalized end to end. The five-symbol example has [its own replay](README.md#reproduction-and-limits).

Use absolute paths to the pinned source and the audit.

```sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build Shared.ProofSystems.FregeDepth
lake env sh "$AUDIT/audit-dec27/rules171/four.sh"
```

The [runner](four.sh) checks for placeholders and warnings and compares [12 axiom reports](Four.log).
