# Note 175 · How many shared bits can a short refutation require?

**Theorem 1.1 survives the assignment check.** There is a stronger guarantee. From any $S$-line refutation, before seeing any values, one can select at most $\lfloor(S-1)/2\rfloor$ genuinely shared variables. Their values suffice to name a side that remains unsatisfiable under **every** completion. This number is sharp. The [circuit bound][circuit] also holds with size $2^{O(\log^8 S)}$ alone for $S\ge2$, regardless of the number of variables.

The [named corollary][named] permits either output on a list containing conflicting entries, as [previously checked](README.md). The procedure below can take the first value for each required name, even on such lists. Its conclusion remains meaningful if the input specifies only the selected names. On the [paper's domain][theorem] this is the ordinary assignment. We prove existence of this procedure, without asserting that every machine allowed by the corollary behaves this way.

## Keep a short proof while removing variables

[Support.lean](Support.lean) proves the following on the pinned [CNF][cnf], [derivation][der] and [semantic inference][rule] definitions. There are subformulas $P\subseteq A$ and $Q\subseteq B$ with a refutation of at most $S$ lines and

$$
2\,|\operatorname{vars}(P)\cup\operatorname{vars}(Q)|+1\le S.
$$

1. Work backwards, starting with the empty clause as the only pending line. Ignore unrequested lines. Each used inference removes one pending line and requests at most two others. Each used axiom removes one and requests none. Thus if $k$ axioms are used, $2k\le S+1$. This counts repeated premises and reuse correctly. Lean proves the invariant with an arbitrary pending set, including proofs where the empty clause occurs before the end.

2. Among the $k$ axioms choose a subfamily $K$ maximizing the number of clauses minus the number of variables they contain. Write $T$ for those variables. The maximum is positive. Otherwise Hall's theorem gives distinct variables, one in each clause. Setting each to satisfy one of its literals would satisfy all the axioms.

3. For **every** family $J$ of remaining clauses, maximality applied to $K\cup J$ shows that $J$ contains at least $|J|$ distinct variables outside $T$. Hall's theorem now matches all remaining clauses to distinct outside variables. Fix those bits to satisfy their clauses, and fix all other outside variables arbitrarily, including names that occur only in the proof. No variable of $T$ has been fixed.

4. In each parity equation, move the contributions of the fixed variables to the right by XOR. Delete lines that become identically true. The [paper's rule][paper-rule] survives substitution. If one premise disappeared, the other alone suffices and may be used twice. If both disappeared, the conclusion disappeared too. The empty clause remains. Every remaining axiom is an original clause supported inside $T$. Retain it on each original side to which it belongs. Now $|T|<|K|\le k$, proving the bound.

The key point is that the fixed values make discarded axioms true **independently of the remaining variables**. Arbitrarily choosing a smaller unsatisfiable subformula would give no such guarantee for projecting the proof.

## Consequences for the actual input and circuit

Let $R=\operatorname{vars}(P)\cap\operatorname{vars}(Q)$. Two solutions of the original sides agreeing on $R$ would splice to satisfy both retained sides. Lean proves this separation as well. More constructively, number the variables of $R$ first. Run [interpolation][formal] on the reduced proof and those bits only. Any solution of the original side at any completion would satisfy its retained clauses, contradicting the answer. Even if an outside variable was originally shared, no extension of this solution to the chosen outside constants is needed.

The selection takes polynomial time in the full input length. Find premises by testing pairs with the [polynomial inference check][infer]. To obtain $K$, find a maximum matching from used clauses to variables by augmenting paths. Start from all unmatched clauses and follow unmatched edges to variables and matched edges back. Every reached variable is matched, or an augmenting path exists. The reached clauses have as neighbors exactly the reached variables. Each reached matched clause is paired with one of them. Their deficiency therefore equals the total number of unmatched clauses, an upper bound for every subfamily. No scan of all subsets is required. Projected tautologies can be recognized by testing the linear system falsifying the clause for inconsistency. Encode distinct names by consecutive indices in a fixed order chosen from the formulas and proof, independent of the supplied values. For each name of $R$ use its first listed bit. All steps fit the polynomial input-length factor of Theorem 1.1.

Apply the [upstream circuit result][construct] to the reduced formulas with exactly $R$ designated as shared. The variable factor in the [paper][end] is now polynomial in $S$, absorbed by increasing the constant in the exponent. Wire those inputs back to their original indices. [Inputs are free][cost]. This bounds the number of gates, even when locating the relevant bits on a tape would take much longer. For $S=1$ an empty axiom gives a constant answer.

## Sharpness

Take $A$ to be $n$ positive unit clauses on distinct variables, and $B$ the single disjunction of the $n$ negated variables. Resolve away one negative literal at a time. The $n+1$ axioms and $n$ inferences give $S=2n+1$. On the all-ones input only $A$ has a solution. Flipping any bit leaves only $B$ satisfiable. Thus every separating function must read all $n$ bits in its support. For even $S$ repeat one axiom before the final contradiction. The sharpness claim concerns the number of relevant variables. It leaves the gate count open.

## Reproduction and limits

[extract.py](extract.py) reads the pinned definitions from Git and compares the working copy. The [ten Lean reports](Support.log) include the support and separation theorems. The complexity analysis, use of upstream interpolation, and general sharpness argument are written proofs. No full upstream build was performed.

[check.py](check.py) independently checks all 20,853 nonempty sets of at most four distinct nontautological ordinary clauses over three variables, allowing the empty clause. For the 4,613 unsatisfiable sets it tests 70,078 divisions into sides. It also checks every pair of premises and conclusion satisfying semantic inference among the 52 affine false sets on three bits under all 27 partial assignments. The [output](check.log) includes the sharp examples through $n=12$.

With Python 3.10+, Lean 4.34.1, the pinned project's compiled Mathlib on LEAN_PATH and SOURCE pointing to the source checkout, run from here.

~~~sh
python3 -I -B extract.py "$SOURCE" | lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true --stdin
python3 -I -B check.py
~~~

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/intro.tex#L11-L15
[named]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Sanity.lean#L208-L224
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Statements.lean#L32-L38
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Statements.lean#L13-L21
[paper-rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/reduction.tex#L7-L13
[infer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Sanity.lean#L228-L234
[construct]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Interpolants.lean#L97-L118
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/reduction.tex#L74-L78
[cnf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L9-L24
[der]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L10-L15
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L10-L37
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L4-L26
