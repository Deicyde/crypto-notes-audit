# Note 172 · What the field equations allow

**For the zero function over the two-element field, the fraction of equation solutions that violate Definition 9.1 approaches one as the gate budget grows.** Even so, exactly the same truth tables have solutions. A separate issue arises in the proof of [Remark 9.5][remark]. Its constant-size derivation works for fixed local polynomials. It fails uniformly over arbitrary polynomial representatives, even ones with four monomials. We can keep the full lower bound in that generality by changing what the proof tracks.

[Theorem 1.2][headline] concerns the clause version. The [Lean theorem][lean] uses [these clauses][gates] and the [shared proof systems][systems]. The authors [exclude the remark’s equation extension from the formalization][scope]. Neither issue below refutes the main theorem.

## A gap on complete assignments

Write each group of selectors in [Definition 9.1(a)][circ] as $\sum_i z_i=1$, retaining the Boolean equations. Use equations for (b)–(d) whose zeros on Boolean inputs express the respective conditions. In characteristic two, three selected wires count as one. For example, use OR everywhere and compute the zero function. On its first wire, the third gate can select **three sources at once**, the zero constant and the first two zero gates. Every asserted equality holds on every input, but three pairwise exclusions fail.

For the zero table fix all types to OR and all argument and gate values to zero. Number gates from one. Gate $i$ has $i$ zero sources, including the constant. Each of its two arguments independently admits $2^{i-1}$ odd subsets. Hence this slice gives $2^{s(s-1)}$ complete assignments, of which only $(s!)^2$ satisfy the clauses. Even counting **all** clause solutions, there are at most $[3(n+s+2)^2]^s$ since the wiring and types determine every value. For $n\le s$ their fraction among equation solutions is at most $2^{-s^2+O(s\log s)}$. This applies arbitrarily far inside the theorem's size range. We count just the paper's variables. Unused variables in Lean would multiply both counts equally.

**Why this cannot change the answer.** In any field a selector group summing to one is nonempty. Retain just one selected member of each group. Each surviving wire and type already obeyed its own implication on every row. All deselected implications become automatic, and the output stays fixed. The converse is immediate. This handles unsatisfiable instances as well as the large family above. It does not by itself transfer proof lengths.

## A limitation of the constant-size justification

The strongest objection is that only a fixed polynomial for each gate type was intended. Under that reading the projected local equations have bounded degree on a bounded number of variables. Expand by the Boolean truth table, deriving the indicators of falsifying assignments from violated clauses by multiplying in the missing literals. Reducing powers and substituting twins with the Boolean equations costs a constant here. A projected selector sum is zero or the twin relation. This justifies the usual reading.

Suppose instead that one equation in the indicated variables can be chosen separately at each size. For $D\ge3$ use

$$
t_{\rm OR}(y^D-a-b+ab)=0.
$$

On Boolean inputs this says exactly that an active OR gate has the correct output. Take two seeds, an internal OR gate on those seeds and a final gate copying its value. The [specified projection][project] sends the selector to one and leaves $y,a,b$ as variables. The [output convention][tau] fixes only the final value. One can take $D=s$ and pad before the seeds as prescribed.

The resulting polynomial has degree $D$ over every field. The canonical clauses of a single projected gate have width at most three. The Boolean equations have degree at most two. Under the [polynomial calculus resolution (PCR) rules][pcr], only multiplication by a variable can raise the running maximum degree, by at most one. Each such increase costs at least one monomial. It therefore costs **at least $D-3$ monomials** to derive this particular polynomial. This is about deriving a specified line syntactically. It does not lower-bound the price of deriving an equivalent equation on Boolean points. The argument does not attribute a choice of large powers to the authors.

## Recovering the bound without deriving that line

Here is a direct modification of [Proposition 13.5][prop]. It works even when degrees are unbounded. Suppose the refutation has size $S\le2^{w/20}$. For sums of squares (SOS) this counts the monomials in the polynomials being squared and in the multipliers. PCR counts all line monomials.

1. First apply the circuit projection into $U'$. Each selector equation vanishes at every Boolean assignment. Each other equation either vanishes identically on those assignments or becomes a function of the at most three variables of one gate constraint, vanishing when that constraint holds. This follows separately for wire equalities, gate conditions and final values from [the explicit substitution][project]. For a NOT gate include its second argument if the representative uses it.
2. In [Step 1][step] keep the monomials of the SOS square roots and multipliers, or those of the PCR lines and the variables used to multiply nonzero lines. This is still at most $2S$ tests. Multiplying a nonzero polynomial by one indeterminate gives a nonzero line. The original probability bound applies.
3. After the random projection, add **one set per used equation** to Step 2. There are at most $S$ such equations, ignoring identically zero polynomials. Include the stage or seed pairs for all its surviving variables as in [the definition of the stage spaces][spaces], and the output-row pair for the single constraint of $U$ implying the projected gate constraint. For a tautology the extra pair is unnecessary. Each new set has size at most four, regardless of powers or cancellations. The total including the empty set is at most $3S+1\le2^w$ for $w\ge100$. This meets the [key lemma][key] without another probability estimate.
4. Fix the key as in the paper. For the set $Z$ just added, the evaluated equation $E^*$ belongs to $\mathcal F(Z)$ since the individual bits do and this space is closed under products. The tagged row ensures $E^*=0$ on $\mathrm{Sol}(Z)$. A character indexed by $\mathcal L$ needs at most two more sets. Thus [Lemma 13.4(b)][functional] applies to the product on a union of at most three sets and gives $\widetilde{\mathbb E}[\chi_u E^*]=0$. This is the needed initial condition for [both remaining steps][end]. PCR still tracks the actual proof lines, including cancellations. SOS uses equality of functions on Boolean assignments.

This repair uses the paper's key, projection and functional lemmas. It does not assume constant-size syntactic derivations, a bound on the exponents, or an equivalence of proof sizes from equal satisfiability.

## Independent check by translating refutations

There is also a direct simulation from the actual [clause equations][twin] that uses the clause lower bound as a black box. It gives the asymptotic bound with a change of constant. Write $P_i=\prod_{j\le i}\bar z_j$, $P_0=1$, and $T_i=z_i+\bar z_i-1$ in a selector group of length $L$.

**PCR.** Derive $H_i=P_i-1+\sum_{j\le i}z_j$ starting with $H_0=0$. The identity

$$
H_i-\bar z_i H_{i-1}=T_i+\sum_{j<i}(z_j z_i-z_jT_i)
$$

uses just the twin equations and the pairwise exclusions. Multiplication by one variable and successive additions cost $O(i^2)$ monomials at step $i$. Subtract the wide clause monomial $P_L$ to get the linear equation. The total cost is $O(L^3)$.

For the rest of a PCR proof replace each monomial by its squarefree part, keeping positive and twin variables separate. This is a linear map on polynomials. Each normalized local starting equation now has bounded degree and costs a constant by the truth-table argument above. Linear combinations commute with normalization. To multiply by $x$, first multiply the normalized premise as usual. For each resulting $x^2 m$, correct it to $xm$ by deriving $m(x^2-x)$ one variable at a time. For a twin use $\bar z^2-\bar z=(\bar z-z)(z+\bar z-1)+(z^2-z)$.

Every original starting monomial uses at most eight distinct indeterminates, even when both signs occur. Only a nonzero multiplication can increase this maximum. There are at most $S$ such steps. Zero lines can share a single derivation of zero. The corrections therefore cost $O(S)$ each, including the addition back into the line. There are at most $S$ corrections since each nonzero multiplication preserves the original premise's monomial count. Each linear selector line used costs $L+1$ in the original proof, so the sum of their cubic bounds is $O(S^3)$. This gives a clause refutation of size $O(S^3)$ ending at the unchanged constant one.

**SOS.** Here equality on Boolean inputs suffices. For the linear selector use

$$
\sum_{i=1}^L z_i-1=-P_L+\sum_{j<i}z_i z_j P_{j-1},
$$

by telescoping $1-P_i$. For a local equation use the weighted sum of indicators of falsifying assignments. Each such indicator contains the monomial of a violated clause. The original multiplier thus gives at most $O((n+s+2)^2)$ times as many monomials in the clause representation. Square terms stay unchanged. For $n\le s$ the logarithm of this extra factor is $O(\log s)$, negligible compared to $s/(\log^2s\log\log s)$. Both simulations therefore preserve [the claimed form of the exponent][headline].

## Reproduction

Run `python3 -B equations.py | diff -u equations.log -`. The [checker](equations.py) tries all nonempty selector masks, grouping identical histories of gate values. It also checks the SOS selector identity on all 32,766 Boolean strings of lengths one through fourteen, and the OR equation in four characteristics. For four inputs and three gates, the two versions have [3,048,192 and 3,132,036 descriptions](equations.log) respectively and attain exactly the same 318 of 65,536 tables. These small instances test the interpretation. The asymptotic count and transfer above are written proofs.

[Degree.lean](Degree.lean) proves the degree bound directly for [the shared inference rules][systems] and [derivations][deriv], verifies the projected OR cost over every field and checks its Boolean values. With the pinned shared library and Mathlib on `LEAN_PATH`, run `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Degree.lean` and compare with [the axiom report](Degree.log). We used compiled imports. We did not rebuild the upstream proof or formalize either transfer argument.

[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/setup.tex#L67-L69
[headline]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/intro.tex#L24-L33
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Statements.lean#L47-L58
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/CircuitBounds/Definitions.lean#L74-L85
[systems]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Algebraic.lean#L41-L80
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/lean/README.md#L46-L52
[circ]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/setup.tex#L9-L26
[project]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/setup.tex#L57-L65
[tau]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/setup.tex#L32-L45
[pcr]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/algebraic.tex#L8-L20
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/algebraic.tex#L146-L153
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/algebraic.tex#L155-L168
[key]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/algebraic.tex#L101-L112
[functional]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/algebraic.tex#L118-L132
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/algebraic.tex#L170-L193
[twin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Algebraic.lean#L28-L35
[deriv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L9-L15
[spaces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000172-circuit-bounds-hard-in-frege/tex/algebraic.tex#L101-L105
