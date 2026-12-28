# Note 169 · Do the short proofs require sharing variables?

**No for a concrete encoding allowed by the paper.** One literal occurs at least $\mathrm{width}\,(H+1)N$ times as a whole disjunct in Lean. In the encoding below, every literal occurs at most once as a whole disjunct. Renaming variables cannot identify these targets. Nevertheless, the same family admits both [Section 5 upper bounds][limits] and retains [Theorem 7.3][theorem]. This matters for the claim that the hard formulas have nearly linear **line** counts even when they require superquadratic **symbol** counts.

## Two different formulas

The [paper][choice] fixes small formulas over negation and conjunction without specifying them. The [formal guide][guide] discloses the choice made in Lean. Call the formal goal $R$. The [encoding][encoding] uses the index of the first occurrence as the name for every equal subformula. It emits the faults at **every** occurrence. In each [site constraint][site] the inactive Top or Bottom test contributes the constant true, since [the height is positive][height]. Its sole fault is the negation of the one shared name. There are [exactly][count] $\mathrm{width}\,(H+1)N$ site constraints.

For a goal $D$ in the [paper's format][paper], take the same expanded constraints. Write OR as $\neg(\neg a\land\neg b)$ and implication as $\neg(a\land\neg b)$. Eliminate constants by writing false as $p\land\neg p$ and true as its negation, using an input of that constraint. A site has occupancy bits and a table constraint has entry bits for $\mu>0$. Give every non-input occurrence a fresh name, even for identical formulas. Use two clauses for negation. For $y=a\land b$ use

$$
\neg y\lor a,\qquad \neg y\lor b,\qquad y\lor\neg a\lor\neg b.
$$

Include a unit clause for each constraint root. Disjoin the negations of the clauses as terms, with no simplification. Every root is a gate with a private name. Only root clauses have one literal. This proves the claimed multiplicity difference for actual parameters. The paper does not prescribe this particular choice.

Write $M$ for the total number of symbols in the original constraint trees. Each original gate produces at most a constant number of gates in the expansion. Both goals have size $\Theta(M)$, because every non-input occurrence contributes faults and each constraint contributes one root test. Input occurrences number at most the count of binary gates plus the number of roots.

## Carrying the proof across

Take a fixed [implicationally complete system][complete] with negation, conjunction and disjunction. Start with either [upstream upper bound][upper]. For each shared name in $R$, choose the output of one copy of its gate in $D$, using the corresponding input for a variable. Rename the old proof accordingly. This is injective because expansion preserves a distinct output for each original non-input occurrence. Send all other variables to distinct names outside $D$. Thus every [extension variable][extension] still avoids the new goal, its definition and all earlier lines. Denote the renamed conclusion by $R'$.

In ordinary Frege put $G=D$. In extended Frege, after the old proof, give each internal node of the disjunction tree of $D$ a fresh name, bottom up, defining it as the disjunction of its two child names or terms. Let $G$ be the root name. In what follows, a guarded assertion $P$ means the line $G\lor P$.

1. **Expose the checks.** Start with $G\lor\neg G$. Descend the target tree. A guarded negation of a disjunction gives the guarded negation of each child, using the defining equivalence when named. At each leaf this gives the guarded form of a gate clause or a root requirement.
2. **Reconcile the copies.** Each original gate has a constant-size expansion, so its guarded equations give its correct guarded truth table in the original operations. In order of increasing original subformula size, compare each output to its chosen representative. The corresponding children agree with their representatives already. Two copies of the same operation on equal inputs must agree. Each comparison uses only a bounded number of guarded lines. This also works for constants expanded with different input bits.
3. **Exclude each original fault.** The representative equations rule out each wrong truth-table row in $R'$. A guarded root requirement and agreement with its representative rule out its negative unit. From $G\lor\neg A$ and $G\lor\neg B$ derive $G\lor\neg(A\lor B)$. Walking up the source tree yields $G\lor\neg R'$. The earlier line $R'$ now gives $G$.
4. **Unfold if needed.** For extended proofs derive each target name's equivalence to its full subtree from the defining equation and the children's equivalences. At the root infer $D$.

These are finitely many sound rule patterns over the stated basis. Equivalence abbreviates a conjunction of two disjunctions. By completeness each pattern has a fixed derivation from its premises. Substitute the displayed formulas in that derivation and reuse the established premises. This costs a constant number of lines and at most a constant times the sum of the sizes of the substituted formulas per application, including intermediate lines. No semantic decision about a growing formula is a rule of this proof.

The ordinary conversion adds $O(M)$ lines and $O(M^2)$ symbols, even with arbitrary target order and parentheses. In the extended conversion the guard is one variable. With a balanced target, the total size of unfolded subtrees is $O(M\log M)$, counting each occurrence once per ancestor. The [source is also balanced][balanced], so this estimate applies to step 3 too. The extended conversion adds $O(M\log M)$ symbols. Both bounds therefore hold relative to the size of $D$.

## Why the lower bound still applies

Use [the general theorem][general] directly. Interpret each fresh name by the subformula it names and each original input by itself. Unused names can denote a constant. In [the denial condition][denies], each gate fault becomes impossible and each root fault contradicts its own constraint. The helper input stays within that constraint. Each disjunct has at most eight symbols. By the [constraint size bound][size], each meaning has size polynomial in $\mu$, and $D$ has size at most $N$ times such a polynomial for fixed $\kappa$. For large $b$ these fit $r$ and $Nr$ respectively. This preserves the exact lower bound without subtracting the conversion cost.

## Verification and limits

[Copies.lean](Copies.lean) uses the [pinned declarations](extract.py) for shared faults, ordinary proofs and extended derivations. It checks repeated unit faults, agreement and absence of source faults from correct copies, and the renaming and freshness steps. [Eleven reports](Copies.log) use only standard axioms or none. [wires.py](wires.py) exhausts [59,536 assignments](wires.log) in 324 small two-root forests over two inputs, including satisfiable forests. In 2,768 assignments copies disagree. Every such assignment fails a gate check. The full proof construction, size accounting and application to the large family are written arguments. This does not cover arbitrary equivalent rewrites of the constraints or rebuild the full project.

With Python 3.10+, Lean 4.34.1 and SOURCE set to the pinned checkout, run from this directory.

~~~sh
python3 -I -B extract.py "$SOURCE" | lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true --stdin
python3 -I -B wires.py
~~~

[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/limits.tex#L3-L6
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/formula.tex#L80-L86
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/formula.tex#L60-L63
[guide]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/README.md#L53-L55
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Tseitin.lean#L48-L66
[site]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Tautologies.lean#L72-L92
[height]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Cylinder.lean#L25-L40
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies/Size.lean#L10-L19
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/formula.tex#L78-L82
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeComplete.lean#L21-L29
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/UpperBounds.lean#L133-L163
[extension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/ExtendedFrege.lean#L10-L21
[balanced]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies.lean#L26-L40
[general]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Main.lean#L48-L64
[denies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Denial.lean#L13-L17
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies/Size.lean#L97-L100
