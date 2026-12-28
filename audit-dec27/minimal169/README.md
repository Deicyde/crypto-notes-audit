# Note 169 · Can repeated or dispensable terms explain the bound?

**No.** The [paper's Theorem 1.1][intro] survives all three of the following requirements together. Every term contains exactly three distinct variables. No variable occurs more than six times, or more than four times with a given sign. Deleting **any single term** destroys tautologicity. The proof bound holds for every ordering and bracketing of the terms. For a balanced choice the two [Section 5 upper bounds][upper] survive as well.

This is a new encoding for the existential statement. The [literal Lean family][source] still has repeated terms. Its constraint roots were studied in the [earlier deletion check](../../v1-audit/169/Core.md) and the [unshared encoding check](../../v1-audit/169/Review.md). Neither the paper nor Lean requires minimality. This comparison found **no defect** in Theorems 1.1 or 7.3. It tests whether the choice of representation is doing essential work in the lower bound.

## From the source to two lists of clauses

Fix an allowed $\\kappa$ and use [the same $b$ as the source][scale]. Write $R$ for the formal tautology. Work with its negation as a list of clauses. A literal is a signed variable, so complementing it just reverses the sign.

1. Drop clauses containing both signs of one variable and suppress repeated literals within each remaining clause. Keep repeated rows. This preserves unsatisfiability by [Lemma 7.2 and the source encoding][taut]. The $h$ remaining clauses have width one through three. Each constraint contributes a surviving root unit, so $h\\ge N$. In particular $h\\ge 2$.
2. Give each occurrence its own copy. For each old variable used more than once, add implications from each copy to the next, closing the cycle. These force complete agreement, and any old assignment extends to agreeing copies. The resulting $m_0$ clauses $C_i$ are still inconsistent. We have $m_0\\le 4h$, as there were at most $3h$ occurrences. Each copy occurs at most three times.
3. Put $C_i\\lor z_i$ on the left, and $\\neg z_i$ on the right, for a private variable $z_i$. Whenever the left clause would have four literals $a,b,c,z_i$, replace it by $(a\\lor b\\lor p_i)$ and $(\\neg p_i\\lor c\\lor z_i)$. Here and below the selector is a fresh **signed** variable with the same sign as $c$. Both clauses can be satisfied exactly when the original one can, for fixed old bits.

The left side alone can be satisfied by setting every $z_i$ and every signed selector true. The right side alone can be satisfied by setting every $z_i$ false. The joint list is inconsistent. Each individual row has distinct variables, so its literals can all be made false, or exactly one chosen literal can be made true.

## Make every clause necessary

Build a binary tree with the left and right lists as the leaves of its two halves. Both halves have at least two leaves. At every nonroot node use two private bits $s,t$ for skipping and selecting. Set both root bits to false. At a fork with child flags $(s_L,t_L),(s_R,t_R)$ impose

$$
 t\\Rightarrow t_L\\lor t_R,\\qquad
 t_L\\land t_R\\Rightarrow s,\\qquad
 s_L\\Rightarrow s\\lor t_R,\\qquad
 s_R\\Rightarrow s\\lor t_L .
$$

Omit the first clause at the root and simplify the other three there. At a leaf with row $D$ impose $s\\lor D$ and $t\\land l\\Rightarrow s$ for each literal $l$ in $D$.

[Tree.lean](Tree.lean) proves by induction that at a fixed assignment of the data variables the subtree is satisfiable in its remaining flags exactly when

$$
 s\\quad\\text{or}\\quad (\\neg t\\text{ and every leaf below holds}).
$$

Thus the whole thing is inconsistent. [Erase.lean](Erase.lean) marks a single occurrence, removes precisely its test, and proves that a satisfying assignment then exists. For a deletion below a fork, select the child on the path and skip the other, with the skipped child unselected. At the site of the deletion keep $s$ false.

| Deleted clause | Local witness |
|---|---|
| Leaf body | All its literals false |
| Test of literal $l$ | Only $l$ true |
| Demand for a selected child | Make the entire subtree true with child flags off. This site is strictly below the root, so one half's assignment suffices. |
| Prohibition on two selected children | Skip and select both |
| Implication out of the left skip flag | Skip both and select only the left |
| Implication out of the right skip flag | Skip both and select only the right |

Skipped subtrees accept any data. This is why even an initially redundant gate check now has a witness of its own.

## Exactly three literals

Split each remaining four-literal body by the same two-clause rule, with a private signed selector and with $s$ last. Pad every binary clause $a\\lor b$ by printing it twice with opposite signs of a private third variable. All output clauses use three distinct variables. Satisfying rows extend independently. When all literals of one row are false, the new bit can be set to make **either** output the unique false clause of that row. This preserves every deletion witness. Disjoin the signed complements of the output clauses as three-literal conjunctions to obtain $D_*$. Each deletion witness now makes exactly the corresponding term true.

The counts include padding and both signs.

* A copy occurs in at most three leaf rows. Each contributes one body occurrence and one guard with opposite sign. No left body needs binary padding. A first selector occurs this way twice. A $z_i$ contributes two occurrences on the left and three on the right. A final selector or padding bit occurs twice.
* A skip bit contributes at most four positive occurrences at its own node and one negative in the parent, doubled if the parent is the root. A child of the root is internal, contributing only three of its own.
* A selection bit contributes two positive occurrences at the parent and one negative, doubled for the **negative** sign at the root. Its own node contributes one negative if internal or at most three if a leaf. Thus six total and four per sign suffice. A copy on a nontrivial cycle actually reaches six.

For $a,b,c$ rows of widths one, two and three after copying, there are $L=2m_0+c$ leaves. Forks contribute $4L-2$ clauses, right leaves $3m_0$, and left leaves $3a+5b+10c$. This gives $14a+16b+25c-2\\le 73h-2$, since $c\\le h$. [Width.lean](Width.lean) checks the cycle, local width transformations, deletion choices and arithmetic.

## Why the actual lower bound transfers

Apply [the general form of Theorem 7.3][general] to this formula. Its premise [Denies][denies] checks support as well as truth after substitution. Give each copy the original subformula as meaning. Give all control bits, $z_i$ and padding bits constant false. Give each selector's **bare** bit the bare meaning of its third literal. Matching the sign makes the signed selector equal to that literal under substitution. Unused names can mean false.

For an original row choose its enclosing constraint. A gate check is true on these meanings and a root requirement is true when that constraint holds. Cleaning preserves that property. A cycle implication has identical meanings at its two ends, so choose any constraint containing the old subformula. An added guard or control with no data can use any constraint. The new guards are true since $t$ is false. A split with fourth literal false puts the old obligation in its first half and makes the other half true. Both padded outputs are true if the old row holds. These operations preserve containment of **all** substituted variables in the one chosen constraint, even for a row which is always true. Thus each output has the local certificate in [Deny.lean](Deny.lean). The code proves that such certificates imply the original `Denies` and `Is3DNF` and that a failed row at every assignment gives a tautology.

By the [constraint bound][bound] and [original size estimate][taut], each meaning has size at most $(42\\mu+9)^{33}$ and $h\\le |R|\\le N\\,O_\\kappa((1+\\mu)^{33})$. Each term costs at most eight symbols and joining costs one per join. Since $\\mu=2b\\kappa$ and $r=2^b$, for fixed $\\kappa$ both eventual budgets $r$ and $Nr$ hold. The [permutation lemmas][perm] preserve these premises for every ordering and parenthesization. This gives the same strict symbol bound, with no proof-conversion cost subtracted.

Use [the same exponent calculation][scale] for any $c<2+1/56$, including $2.017$ at $\\kappa=1840$. The threshold may depend on the fixed system. For $J$ terms the balanced output has nesting at most $\\lceil\\log_2 J\\rceil+3\\le\\lfloor\\log_2 |D_*|\\rfloor+4$. The construction applies even before the eventual size threshold. It can be implemented on the explicit source tree by list scans, signed equality, sequential fresh indices and balanced pairing. Even unary indices and quadratic scans cost polynomial time. These are the quantifiers and size convention of [Hard][statement].

## Short proofs still transfer

Let $M=|R|$. We have $|D_*|=\\Theta(M)$ because every root unit survives and each occurrence of a constant, unary or binary gate contributes a surviving row. Even when two children share a name, equal input values give a surviving row. No proper child has the output's name, by strict size decrease. Each gate originally contributed at most four rows of bounded size.

Start with the [source upper bounds][upper] for a fixed complete system with the stated basis. Rename each used old variable to a representative copy. Send other variables injectively outside the whole new goal, which keeps [extension definitions fresh][extension]. For ordinary proofs use the guard $G=D_*$. For extended proofs, after deriving the renamed $R$, give the new disjunction's internal nodes fresh names bottom up and take its root name as $G$.

1. Derive $G\\lor P$ for every output clause $P$ by walking down the new disjunction. Start with $G\\lor\\neg G$ and use the defining equations in the extended case. Combine each pair of padded or split clauses back into its guarded original.
2. Derive $t\\Rightarrow s$ under the guard from leaves upward. The leaf uses its body and at most three tests. At each fork use the two child implications and the displayed four clauses. Descend from the simplified root to force all flags off under the guard. Recover the left and right lists, eliminate first selectors and use the right units to recover all copied clauses.
3. Traverse each implication cycle forward and backward to relate every copy to its representative, using line reuse. This gives every original row on representatives. Suppressed repetitions and dropped tautological rows cost only bounded local inferences. Combine guarded negations of the source terms up the old disjunction to get $G\\lor\\neg R'$ for the renamed $R'$. Its earlier proof gives $G$. Unfold names in the extended case to get the actual goal.

As in the [unshared proof transfer](../../v1-audit/169/Review.md), each step uses a fixed finite set of sound patterns. Write implications using negation and disjunction. [Completeness][complete] supplies fixed derivations with arbitrary formula substitutions. There are $O(M)$ additional lines, $O(M^2)$ additional symbols for ordinary proofs, and $O(M\\log M)$ for extended proofs on balanced trees by summing subtree sizes. This preserves the asserted polynomial ordinary size, nearly linear line count and nearly linear extended size.

## Replay and scope

Run with Python 3.10+, Lean 4.34.1 and the pinned source checkout.

~~~sh
sh replay.sh "$SOURCE" | diff -u verified.log -
~~~

The [25 Lean reports](expected.log) use only standard axioms or none. [extract.py](extract.py) checks the pin and copies the original [literal][lit], [formula][formula], [support][vars], [denial][denies] and [DNF][dnf] definitions. The tree proof treats leaf assignments abstractly. The finite tests independently build the full signed encoding, isolate [1,020 individual clauses](check.log) in four examples, and check extraction of the original rows by reverse unit propagation. The generic wiring into fresh variables, certificate construction, occurrence counting by role, asymptotic bounds, time analysis and Frege proof transfers are written arguments. The source lower and upper bounds are used as published. This is not a Lean formalization of the entire strengthened theorem.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/intro.tex#L9-L15
[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Tseitin.lean#L48-L66
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/UpperBounds.lean#L133-L163
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Main.lean#L75-L147
[taut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies.lean#L14-L40
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Main.lean#L48-L64
[denies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Denial.lean#L13-L17
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies/Size.lean#L97-L100
[perm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies/Parentheses.lean#L81-L92
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Statements.lean#L16-L78
[extension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/ExtendedFrege.lean#L10-L21
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeComplete.lean#L21-L29
[lit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L6-L24
[formula]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L8-L55
[vars]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/Basic.lean#L37-L42
[dnf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Formulas.lean#L14-L30
