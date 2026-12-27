# Note 169 · How much can the proof system vary?

**Verdict.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/intro.tex#L9-L15) and [formal theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Statements.lean#L16-L36) agree. For each exponent below $2+1/56$ there is one explicit family. Each fixed finite Frege system gets its own threshold. I found no defect under these quantifiers.

The [earlier review](../../model-quantifiers/Frege.md) added the entire target as an axiom to test a common threshold. A stronger test uses **just two rules**. One is a fixed axiom and every formula in either rule has at most five symbols before substitution. The number of premises matters. Conversely, the proof gives a common threshold for systems of arbitrary rule count when the total size of each rule is suitably bounded.

## Two rules suffice if one may depend on the target

Let $A$ be any tautology of size $a$ and nesting depth $d$. Use the fixed axiom $p\to p$. The second rule has one schematic variable $q_B$ per distinct subformula $B$ of $A$. For each subformula **occurrence** include the two premises

$$
q_B \to G_B,\qquad G_B\to q_B.
$$

Here $G_B$ is the outer gate of $B$ applied to its children's names. A constant stays itself and a variable gives $G_B=q_B$. The conclusion is $q_A$. The rule is sound under every assignment. The premises force each name to equal the evaluation of its subformula on the input names, by induction on the formula. This uses the same name at repeated occurrences, including repeated input variables.

Every premise has at most five symbols. There are $2a$ premises and the conclusion has size one. Under the **single** substitution $q_B\mapsto B$, both premises become $B\to B$. One earlier instance of the fixed axiom per occurrence supplies both. This is legal under the [rule and proof definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L64-L90) and [unrestricted premise reuse](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L10-L15). No abbreviation is introduced into the proof. Each $B$ is written out twice.

The sum of subformula sizes over occurrences counts each symbol once per ancestor, including itself, hence is at most $(d+1)a$. The proof costs at most $(2d+4)a$ symbols including $A$. For [the actual shallow family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Main.lean#L101-L111) with $a\le n$, this is at most $(2\lfloor\log_2 n\rfloor+12)n$, eventually below $n^{2.017}$. Adding both rules to a [fixed complete system on the full basis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Sanity.lean#L17-L22) also works, since all its old derivations remain available and both schemes use that basis. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/prelim.tex#L5-L15) does not require completeness for the lower bound.

This system changes with the target. Indeed $a\ge N$ by [the size estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies.lean#L26-L40), so its second rule has unbounded arity even though its individual formulas remain tiny.

## How much uniformity does the proof give?

Fix [the paper's parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/formula.tex#L7-L15) with $\kappa\ge88$ divisible by eight, $s=30\kappa$, $r=2^b$ and $u=r^2$. For a rule $R$ let $D(R)$ count all schematic symbols in the premises **and** conclusion before substitution. Tracing the proof gives the following stronger statement. For all sufficiently large $b$ depending only on $\kappa$, the [exact lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Statements.lean#L51-L64) holds simultaneously for **every** finite system satisfying

$$
\max_R D(R)\le
\left\lfloor\frac{r}{(20s+10)(1+2\cdot5^s)}\right\rfloor.
$$

* With $p$ premises, the [equation count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Balancing/Inferences.lean#L65-L76) is $5^sD(R)$. Each formula costs at least one symbol, so $p+1\le D(R)$. The [bound on the number of atoms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Balancing/Inferences.lean#L86-L103) is therefore at most $(1+2\cdot5^s)D(R)(20s+10)r\le u$.
* The [balancing proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Balancing/Inferences.lean#L134-L168) uses a sum to choose a common constant. In its line 137 take $c+1$ to be the maximum of $p+1+2\cdot5^sD(R)$ over the rules including the [two auxiliary rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Balancing.lean#L19-L23). They cost eight and four symbols respectively, so they fit eventually. Only domination of each individual rule is used at line 168. This choice makes the required fan-in inequality hold at this $b$, regardless of rule count.
* The [remaining estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Balancing.lean#L75-L94) require only $4\cdot5^s\le r$, $4\le r$ and the displayed parameter restrictions. A proof costing at most $S=N^2u^{\kappa/8-10}$ would then give a balanced refutation of size at most $uS$, contradicting the [system-independent strict bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Main.lean#L20-L38). Here $N^2u\le S\le N^2u^{\kappa/8}$ as required. The [conversion to the family index](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Main.lean#L111-L123) introduces no further dependence on the system.

In particular, a common bound on both arity and individual schematic formula size suffices. Bounding just the latter fails by the construction above. The gap between this sufficient growth bound and the example remains open in this check.

## Which presentations are covered?

[`terms`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Formulas.lean#L14-L30) forgets parentheses and preserves literal order inside each term. The formal statement permits permuting whole terms. Reordering literals within terms is also safe via [`Denies`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Denial.lean#L13-L17) and [`proofs_are_large`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Main.lean#L47-L71). Keep the [original substitution](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies.lean#L49-L54). Reordering preserves size, the set of substituted variables, and each term's truth value on every assignment, hence preserves the witness for each term. This argument does not cover arbitrary logically equivalent formulas. The upper bound on size, local contradiction and variable support still matter.

## Replay and scope

From this directory, with Python 3 and Lean 4.34.1 installed through Elan, run

```sh
bash run.sh /absolute/path/to/crypto-notes
```

[The extractor](replay.py) reads the pinned definitions from Git. [`moving_rule` and `fits`](Arity.lean) check the two-rule construction, its exact cost bound and the per-rule arithmetic. [The log](Arity.log) contains only standard Lean axioms. The common-threshold deduction and the presentation argument are source-level proofs. This replay does not rebuild the upstream development.
