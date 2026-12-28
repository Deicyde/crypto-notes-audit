# Note 192 · Can linear infeasibility explain the hard instances?

**No.** Take exactly the fixed binary equation and constraints used in [the proof of Theorem 1.1][hard]. On some arithmetic progression $n=b+kt$ with $t>0$, deciding whether the first word can have length $n$ is still undecidable. Yet on **every** input in this progression a single formula $x(k)=u+k v$ supplies nonnegative integer lengths satisfying every linear constraint. Even the counts of both letters on the two sides agree for every substitution at these lengths. The obstruction is equality of the ordered strings.

This checks the actual template in the proof. There is no need to choose a different enumerable set, modify the multiplication gadget or encode data in variable names.

## Where the machine enters

The [paper][paper] asks for nonnegative lengths and allows signed coefficients. The [shared theorem][dprm] gives a polynomial description. At [the interface][bridge] the tuple has type $\mathbb N^{d+1}$ and is cast into the integers only for evaluation. In particular there is a first coordinate and a negative integer root cannot count as a length. The [monomial recursion][mono] sets the empty product to one, including when other factors evaluate to zero. The [projection][projection] identifies the designated lengths in both directions.

[Main][hard] takes the halting set of programs evaluated at zero. Numbering a program and then decoding its number recovers that program. A decider on the numbers would therefore decide halting on the programs themselves. Call the fixed template $I$ and this undecidable set $K=I.\mathrm{firstLengths}$. The only change with input $n$ is appending the form $1\cdot |X_0|-n=0$. The [evaluation][forms] is an integer sum, so this tests equality even at zero. Variable 0 already occurs. The word equation stays strictly regular and every constraint refers only to occurring variables.

The [promise definition][promise] requires the partial recursive machine to halt with the correct answer on every promised input. The [composition lemma][composition] applies because this map sends **all** natural numbers inside the promise. The fixed objects can be stored once. Converting the [lists of integer terms][coding] to conventional equations, collecting repeated terms and sorting and deduplicating the constraints are computable and preserve their conjunction. Thus a solver expecting finite sets would also decide $K$.

## A single affine assignment across an undecidable progression

List the finitely many occurring names once, with 0 first. Since $K$ is infinite, take an increasing sequence of its elements and a genuine solution at each. This step requires no algorithm for recognizing $K$. In the sequence of length vectors some earlier vector $p$ is coordinatewise at most a later one $q$. Indeed a sequence of natural numbers has an infinite nondecreasing subsequence, by either an infinitely repeated value or successive increases when each value occurs finitely often. Thin once per coordinate.

Put $v=q-p$ and $t=v_0$. Then $v\ge0$ and $t>0$. For every fixed constraint $c+\sum_j a_j x_j=0$ the difference of its two evaluations gives $\sum_j a_jv_j=0$. Hence adding $k v$ to **any** solution vector preserves all these constraints for every $k\ge0$. This need not preserve the word equation.

For each residue modulo $t$ meeting $K$, take the least member $b$ in that residue and the length vector $u$ of a solution there. The assignment $u+k v$ passes all fixed constraints and its first entry is $b+kt$. One of these finitely many progressions must have undecidable index set
$$
\{k\ge0:b+kt\in K\}.
$$
Otherwise combine the finitely many deciders, rejecting absent residues and values below their first member, and decide $K$. This is an existence argument. Finding the first member of every nonempty residue uniformly from arbitrary program descriptions was never required.

By [strict regularity][strict] each variable contributes the same letter counts to both sides. The constant letters also balance, since the fixed equation has a genuine solution. Thus on the selected progression even substituting strings consisting entirely of the first letter at the displayed lengths passes both letter-count tests. In particular [collapsing the alphabet to one letter][one] makes the whole progression feasible.

**How far can the linear witnesses be from actual solutions?** For every total computable bound $B(k)$, infinitely many accepted indices $k$ require some word longer than $B(k)$ in every genuine solution. Otherwise test all binary words up to that bound for each of the finitely many names and hard-code the finitely many missed indices. This would decide the progression. The [formal search][search] also checks that variables outside the finite list supply no extra information.

## Evidence and limits

[Lean](Rays.lean) checks existence of a comparable pair with positive first-coordinate gain and preservation of each signed affine equation, including repeated or zero coefficients. The [output](Rays.log) is from Lean 4.34.1 with matching Mathlib. The residue argument, letter counts and machine implications above are by hand. We do not compute the particular progression or claim a fresh build of the upstream development.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Rays.lean | diff -u Rays.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L7-L23
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L45-L73
[dprm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Diophantine.lean#L10-L18
[bridge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L26-L40
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L22-L66
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L71-L91
[forms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L57-L83
[promise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Partrec.lean#L16-L22
[composition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Background/Computability.lean#L18-L28
[coding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L95-L109
[strict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L39-L53
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/OneLetter.lean#L36-L49
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Enumerable.lean#L27-L49
