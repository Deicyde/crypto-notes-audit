# What the formal statements allow

**A formula can grow from 3 to 3,000 literal occurrences and still pass the same renaming check.** Note 173 gives a particularly simple way to see why equality of the clauses present does not determine how many times each one appears.

These examples use the [pinned upstream revision](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). Some quantify choices the authors explicitly document. None disproves a main theorem. The [reproduction instructions](#reproduce-the-checks) distinguish machine checks from mathematical arguments.

## Note 173 · Repeating a clause changes size

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/setup.tex#L3) keeps a list of clauses, permits repetitions and counts variables plus clauses. Lean [counts literal occurrences](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CNF.lean#L25-L30). For the same list of three-literal clauses these conventions are easy to relate if all variables occur. The [authors discuss the counting convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/README.md#L22-L26). A separate question is whether renaming preserves the list.

Take one variable x and one clause C = (x ∨ x ∨ x). Use the identity as the variable renaming. The [Renamed predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Formulas/ThreeCNF.lean#L44-L47) asks whether every clause appears exactly when some original clause maps to it. All these outputs pass.

| Output | Paper size of output | Lean size of output |
|---|---:|---:|
| One C | 2 | 3 |
| Two copies of C | 3 | 6 |
| 1,000 copies of C | 1,001 | 3,000 |

This works for every positive number of copies. Conversely, arbitrarily many original clause identifiers with the same contents can map to a single output occurrence. Even the [labeled listing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Numbering/Listing.lean#L18-L31) permits an entry to repeat. Distinct labels distinguish different source identifiers but do not prevent repeating a labeled entry. Dropping *distinct* identifiers is possible in the unlabeled predicate only.

**Where it matters.** The [named family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Main.lean#L20-L46) uses this predicate. The [proof rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/SequentCalculus.lean#L54-L66) use only clause membership, so repeating clauses leaves the available proofs unchanged. Even the [theorem's size bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L26-L35) allow a growing repetition factor. Starting with a valid family of size S, print n copies for n ≥ 2 and leave smaller inputs alone. The new size nS still lies between n^(d+1) and n^((c+1)(d+1)), since 1 ≤ d+1. The short-proof bound only loosens. Printing the copies takes polynomial time in the input and enlarged output. Thus the issue survives an asymptotic size check.

The example limits what one can infer about the exact list from the name alone. The source generator may produce precisely the intended list. The hierarchy statement remains valid. To guarantee counts, use a permutation of the mapped source list, or require each labeled entry once before dropping its label.

[Lean model](ClauseCopies.lean) · [Results](ClauseCopies.log). The model reproduces the list predicates, omitting two unused finiteness fields. Both example types are finite. Lean checks duplication, collapse and literal counts. The argument about proof rules and asymptotic bounds is by inspection.

## Note 143 · An even cover need not be a partition

The [paper's explanation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/tex/cut.tex#L3-L7) and [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/tex/plain.tex#L23-L29) divide inputs into disjoint rectangles. Think of each input as a cell in a grid. The row gives one group of bits and the column gives the rest. A rectangle picks some rows and columns. The function must have one value throughout each rectangle.

The [Lean condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Definitions.lean#L48-L67) permits picking a rectangle at random and then picking a cell uniformly inside it. Every cell must have the same final probability. The [authors disclose](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/README.md#L35-L37) that rectangles can overlap. The following example shows that even **changing the split and replacing every rectangle** cannot always produce a disjoint partition at the same rate.

Take four bits, interpreted as an integer with the low bit first. Set the function to 1 on {0, 2, 4, 5} and to 0 elsewhere. At rate 1/4 each large rectangle needs at least two rows and two columns. At most 1/4 of the probability can be in small rectangles. For the low two bits against the high two bits, the following six rectangles each get probability 1/8. The cell number is row plus column.

| Rows | Columns |
|---|---|
| 1, 3 | 0, 8 |
| 1, 3 | 0, 12 |
| 2, 3 | 4, 8 |
| 2, 3 | 4, 12 |
| 0, 1 | 8, 12 |
| 0, 2 | 8, 12 |

Every zero cell appears twice and gets probability 2 × (1/8) × (1/4) = 1/16. Give each of the four 1-cells a singleton rectangle with probability 1/16. This meets the small-rectangle limit exactly.

In a disjoint partition with uniform cell probabilities, the large rectangles would have to cover at least 12 of the 16 cells. The [exhaustive check](rectangle_certificate.py) tries all 16 ways to split the bits, generates every large constant rectangle, and recursively removes the cells of each candidate before selecting the next. The [maximum is 10](rectangle_certificate.log). This separates two finite conditions. [Theorem 8.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/tex/plain.tex#L4-L15) asks for a sumset decomposition for sufficiently large inputs. The [formal theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Statements.lean#L33-L43) also specifies rectangles. This four-bit example does not contradict either conclusion.

## Note 159 · Different samplers can have disjoint outputs

The [paper's sampling recipe](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/limits.tex#L34-L38) assigns parameters to a specific formula. The [formal result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L235-L237) allows any qualifying family for the formula case. The [authors explain this distinction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/README.md#L60-L64). The following example shows how far the choices can differ.

Use the rational numbers, one variable, degree 2, matrix degree 1 and gap 1/2. These satisfy the [standing assumptions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L14-L21). Draw t uniformly from a nonempty finite set A and return c(t)x², where

**c(t) = −1 − (t − 1)(t − 2)(t − 3).**

On positive integer grids the paper's sums and products of sampled inputs, ones and inactive zeros give nonnegative coefficients. Our coefficients are always negative there. With A = {1, 2, 3, 4, 5, 6}, the two samplers never return the same polynomial.

| Sampler | Coefficients on that grid | Average rank of the one-entry matrix [1 + coefficient] |
|---|---|---:|
| Paper formula | Nonnegative | 1 |
| Alternative | −1, −1, −1, −7, −25, −61 | 1/2 |
| Required lower bound for a rank-one target | | 1/4 |

**Why the alternative qualifies for all matrices and all finite grids.** The [factor κ](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L51-L54) is 16. The [formula allowance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L205-L213) is 3 × 16 × 80 = 3,840 leaves. A [scaled product of x with itself](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L147-L174) uses two. Each coefficient has parameter degree at most three.

For a target r x² of rank R > 0, take an R by R minor of the [matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L23-L34) that is nonzero at r. Its determinant as a function of the coefficient is a nonzero polynomial of degree at most R. Composing with the nonconstant cubic gives a nonzero polynomial of degree at most 3R. At any t where the matrix has rank s < R, constant row operations make at least R − s rows of the minor vanish at t. Each contributes a factor of the corresponding linear term to the determinant. Summing these losses over A gives at most 3R. The expected rank is therefore at least (1 − 3/|A|)R. This implies the [required bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L188-L200) with the extra factor 1/2 whenever the expression is positive. Otherwise nonnegative rank suffices, including R = 0. Compare the [paper's minor argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/limits.tex#L57-L66).

[Lean model](Sampler.lean) · [Results](Sampler.log). Lean checks the signs, sample and one-entry matrix arithmetic. The general minor argument above is a mathematical proof. This alternative is allowed by the statement. It makes no claim that the [upstream construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Circuits.lean#L20-L33) uses it. The explicit branching-program statement is separate.

## Note 178 · A general solver can print an unnecessarily long answer

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/tex/intro.tex#L16-L30) describes the same algorithm speeding up on certain groups. The [general](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L17-L23) and [restricted](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Statements.lean#L42-L51) statements each ask for a solver. The restricted one receives d. The [authors disclose](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/README.md#L51-L54) this. An example shows that the difference affects the time needed even to print an answer.

On n points, supply no generators and put the empty string at every position in both inputs. Only the identity permutation is available. This trivial group is in Γ₂ via [a chain of length zero](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L60-L65). The [answer format](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Definitions.lean#L20-L48) permits a representative and a list of generators. The identity followed by any number of copies of itself describes exactly the right set.

Modify a general solver only on these easy inputs. Have it return the identity with T = n^⌊log₂ n⌋ copies of the identity. Recognizing the inputs, counting to T and writing T copies of a polynomial-length identity table take time polynomial in the input length plus T. This fits the [general time allowance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L30) under the same assumptions as the original solver.

The [tree code](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L17-L33) for a list of T identical entries p has length 1 + T × (1 + length(p)). The [wrapper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L99-L115) adds bits. The [machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/Basic.lean#L68-L77) writes at most one bit per step. At n = 256 the list alone needs more than 2⁶⁴ bits. For n = 2ᵏ, T = nᵏ eventually dominates every fixed polynomial in n. Input length on this family is polynomial by the [table encoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L174-L183). Even a different implementation would have to print all those bits to return this exact answer. A separate solver given d = 2 can instead print a short equivalent description.

This deliberately inefficient answer shows why the two existence claims do not force an arbitrary general solver to speed up. It does not rule out a single fast algorithm. Indeed, the [general proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L26-L32) and the [restricted proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L65-L72) use the same mathematical description function. The graph corollary [computes its own degree bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism/Main.lean#L75-L85).

[Lean model](OutputLengths.lean) · [Results](OutputLengths.log). Lean checks the output lengths and growth inequality. The solver construction and group argument are mathematical. No large output was allocated.

## Note 184 · Eight zero-weight slots use a different address

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L40-L51) fills unused slots in an eleven-slot test with (M, v). For the additivity test, [Lean passes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L39-L46) (M, v), (M, w) and (M, v+w) to [the three-term constructor](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Constraints.lean#L35-L49). Slots 4 through 11 inherit the third address. They differ from the paper whenever w ≠ 0, with probability 1 − 1/qᴿ within this test. Since those slots have zero weight, both tests give the same answer on every assignment. Each slot remains uniform, although the joint address lists differ. An exact implementation comparison should either match the paper's padding or ignore zero-weight slots.

Separately, the [homogeneity branch](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L66-L71) with a = 1 has all eleven locations equal to (M, v). This event alone has probability 1/(8(q−1)). The test then checks a value against itself. This illustrates the existing distinction between eleven slots and eleven distinct locations. The paper makes no general distinctness promise.

[Finite check](padding.py) · [Results](padding.log). These are one-dimensional illustrations over fields of sizes 2, 3 and 5. The script exhausts every assignment on the coordinate and compares each slot's distribution. The general statement follows from the formulas above.

## Note 141 has two different thresholds for Theorem 5.2

In [note 141](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm), Theorem 5.2 says a constraint instance with several domains has a solution if it admits a stable family through level K + MN. The proof uses M to count how many times the level may have to decrease. The Lean theorem takes a larger M. The authors [disclose this choice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/README.md#L49-L53). The difference matters because higher levels require checking more variable sets. The smaller threshold is the stronger result.

Take domain size bound d = 3, maximum constraint arity r = 2 and operation arity ℓ = 2. The paper counts Taylor algebras on nonempty subsets of a labeled three-element set. The [script](check.py) tries every binary operation for each size, checking [idempotence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/induction.tex#L3-L7) and every possible identity in the [Taylor definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L48-L53). It finds 1, 2 and 27 qualifying operations per subset of size 1, 2 and 3 respectively.

| Quantity | Result |
|---|---:|
| Paper M = 3 × 1 + 3 × 2 + 1 × 27 | 36 |
| Lean listLength = 2^d × d^(d^ℓ) | 157,464 |
| K = r × (2^d × r)^(dr) | 33,554,432 |
| N = max(ℓ^d, 3d) | 9 |
| Theorem 5.2 in the paper | 33,554,756 |
| Lean multisorted_theorem | 34,971,608 |

**Why the generic lemma at 36 is insufficient.** Give one variable each of the 27 three-element Taylor algebras as its domain. Lean's height counts *all* smaller operation tables, including non-idempotent ones, plus every equal-size table obtainable by a surjective homomorphism from a domain. Here equal-size surjections are permutations. Renaming the 27 qualifying tables gives exactly those same 27 tables. Height is therefore 1 + 16 + 27 = 44. At h = 36 the helper `levelSuffices` rules out counterexamples with height below 36. This example violates that hypothesis. A tighter induction or another argument would be needed to recover the paper's stated level by this route.

**A witness that separates the hypotheses.** Take 33,554,757 variables, repeating the first of the 27 domains for all extra variables. Use no constraints. Let z be the all-zero assignment on domains labeled 0, 1, 2. Set Z(T) = {z} if |T| ≤ 33,554,756 and Z(T) = ∅ otherwise. This gives a family in Lean's representation by full assignments.

For each prime 2 and 3, the one-row table containing z fixes every required tuple and is supported on Z(U) for every U of size at most the paper level. Restrictions preserve membership. At the next level, U can be the full variable set, yet Z(U) is empty. This contradicts `Stable.exists_tuple`. Thus this particular witness cannot be supplied unchanged to the Lean theorem. This reasoning uses the definitions directly. The script checks the cardinalities without constructing the large family.

**Scope.** The instance is solvable and has another family at every level, obtained by taking {z} on every set. This example distinguishes the predicates on the supplied family. Both implications about solvability survive this example. Theorem 1.2 and Remark 5.3 use the larger explicit bound and are unaffected.

[Paper constants and statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/induction.tex#L23-L31) · [Lean theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction.lean#L135-L155) · [table inclusion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction/ListOfAlgebras.lean#L20-L25) · [height criterion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Induction.lean#L28-L41) · [family and extension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/StableFamilies.lean#L17-L44) · [main theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Main.lean#L45-L58) · [Enumeration](check.py) · [Results](check.log).

## Note 141 permits an out-of-range prime limit

Use the domain {0}, a single variable x and the constraint R(x) where R is the empty unary relation. At every level k ≥ 1, the only partial solution is the empty assignment. With d = 1 there are no primes to test, so the assignment survives and the algorithm accepts. With d = 2, fixing the empty assignment requires its weight to be one, the marginal equation makes it equal to the sole total assignment's weight, and support forces that weight to zero. The algorithm rejects.

The [introduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L17-L29) permits singleton domains and suggests choosing d equal to the domain size while requiring d ≥ 2. The [paper theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/tex/intro.tex#L58-L60) and [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L22-L28) correctly require d ≥ 2. The raw predicate in [Definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Definitions.lean#L65-L94) and the machine in [the runtime claim](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/Statements.lean#L55-L60) also accept inputs outside that range. The script enumerates both weights for the test modulo 2. The singleton language has a Taylor polymorphism because its unique binary operation satisfies the identities and preserves the empty relation vacuously. Use d = max(2, |D|) to avoid this caller error. The note's README already includes 2 unconditionally at line 22.

## Note 154 permits perturbations outside the paper's rank domain

In [note 154](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp), take G = K₄, v = 4, d = 3 and h = 1. Every set of at most two vertices has enough outgoing edges. The size condition gives Λ = 2^528 and L = 49 × 2^2119 at equality. The resulting graph is complete on n = 4(3 + 2L) vertices. Pair consecutive vertices starting at 0. The singleton cut {0} meets exactly one matching edge, so its unshifted slack is zero. Change that entry alone to −1/8. Its absolute change equals the allowed radius 2^(−v/2−1).

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L169-L170) explicitly requires nonnegative matrices. The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L59-L65) accepts this perturbation. For any positive semidefinite matrices A = XXᵀ and B = YYᵀ, tr(AB) equals the sum of squares of the entries of XᵀY. It cannot be negative. Hence the altered matrix has no positive semidefinite factorization at any size. Lean's lower-bound predicate is true for every proposed bound on this input. The script checks the base graph, the size arithmetic and the changed entry symbolically. The trace argument is mathematical and the expanded matrix is never allocated.

All nonnegative cases in the paper are still covered, and the upstream sanity check supplies a finite factorization on that domain. A paper-facing wrapper could explicitly require nonnegative entries. Equivalently, the existing predicate could document its behavior outside the finite-rank domain.

[Rank domain](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L14) · [Slack matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L27-L29) · [Admissibility](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L40-L49) · [Finite factorization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Sanity.lean#L136-L142) · [Checks](check.py) · [Results](check.log).

## Note 164 · One input bit can cost a quadratic number of steps

The [paper's RAM discussion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L10-L13) counts input bits read. The [Lean simulation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L38-L46) counts instructions. Its space accounting also includes the position in the stream of random words via a T + 1 factor, even when the program draws none. The [authors disclose both choices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/README.md#L36-L39).

Take a nonempty n-bit array, one bit per word, with n² < 2ʷ. A fixed eight-instruction program obtains the length, sets a register to one and squares the length. A loop subtracts one from the counter until it reaches zero, then the program reads bit 0, prints it and halts.

| Input length | Input data reads | Machine steps | Random words consumed |
|---|---:|---:|---:|
| 2 | 1 | 18 | 0 |
| 16 | 1 | 774 | 0 |
| 1,024 | 1 | 3,145,734 | 0 |

The loop takes three instructions per decrement, giving 3n² + 6 steps including setup and termination. The length instruction reads metadata. No other instruction reads a data bit. The program uses registers but never modifies data memory. Thus the two resource measures can differ by an unbounded factor even for a single fixed deterministic program.

[Lean proof](ReadCount.lean) · [Results](ReadCount.log). The proof imports the upstream [interpreter](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L69-L99) and checks the trace, memory and stream for all such inputs. The example computes the first bit. It distinguishes the time measures and does not challenge the lower bound for the paper's function. The [RAM result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L126-L133) guarantees a step lower bound. A read lower bound would need a simulation charging only actual reads.

### Why simply changing the time unit would fail

Consider a hypothetical edit to the [RAM theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Machines.lean#L126-L133). Measure T in input reads everywhere, while retaining its other assumptions, including the arbitrary distribution on a stream of words and the T + 1 factor in the space bound. In this modified model **a fixed program can compute any Boolean function of n bits in exactly n reads and logarithmic counted space**.

1. For that length, store a complete depth-n binary decision tree on the stream. Each node has a depth and a label. Only leaf labels matter. They give the desired truth table. Write each node before its left and right subtrees. A [point mass](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Definitions.lean#L79-L82) at this finite stream is independent of the actual input.
2. At depth j, read bit j. For zero, the next record is the left child. For one, discard the left child's own record and scan until the next record at depth j+1. All intervening descendants lie strictly deeper, so that record is the right child. The depth increases by one under either choice.
3. After n reads, print the label. Seven registers of width ⌊log₂ n⌋+1 suffice for positive n. No writable memory cells are used. The uncharged work can be exponential. The position on the stream carries the information about the path already taken.

For any fixed machine constant a, taking s = 0 and S = ⌈log₂(max(1,a)(n+1))⌉ + aw meets the modified space inequality. For the theorem's n = 5N distinct input bits, choose the leaf labels for the requested output in any fixed ordering. Eventually S ≤ cn for every fixed c > 0 and n/S > 2¹⁰⁰⁰. The putative lower bound n log₂(n/S)/1,000 then exceeds n, contradicting the read count.

The actual statement charges all machine steps. Its T + 1 then covers the possible stream positions. The paper's ordinary branching program also has no free access to an uncounted stream position. This example rules out combining the two conventions without additional restrictions.

[Lean program](Tape.lean) · [Results](Tape.log). Lean proves the zero-memory property. The executable tests compare instrumented traces with the unmodified interpreter for 2,280 runs, including every truth table and input for lengths one through three. The general decision-tree argument above is by induction on depth. No claim is made that a program was tested on all lengths.

## Note 216 · Equal individual probabilities can hide different joint behavior

In [Appendix A](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/stars.tex#L4-L16), the paper selects eligible pairs by adding independent uniform labels at their endpoints modulo one and comparing the sum with a threshold. In [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Clusters/Selection.lean#L22-L25), both endpoint Gaussian labels must pass a cutoff. The [authors report](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/README.md#L49) a change in eligibility and auxiliary variables. The distribution of overlapping selections can differ even when both rules regard the same two pairs as eligible.

Color a path through a cubic tree blue and all off-path neighbors and their surrounding branches red. Every vertex on the path has one red neighbor. Each such red neighbor belongs to neither a star nor a pair. Two consecutive path edges are therefore eligible under [both rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Clusters/Free.lean#L14-L28). Only a finite neighborhood is needed. It has positive probability in the truncated coloring. Take the finitely many contributing [arc variables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Definition.lean#L31-L43) sufficiently close to zero and the vertex variables close to ±16. The resulting noise is close to ±2 and [pins the desired colors](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Messages.lean#L25-L31) independently of incoming messages.

Condition on that neighborhood. For the paper's rule, fixing the shared uniform variable leaves each sum independent and uniform modulo one. If one pair has conditional probability u, both occur with probability u². In the [checked construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Clusters/Selection.lean#L99-L120), let p be the probability that one Gaussian passes. One pair has probability p² and both together have probability p³, strictly above p⁴ for 0 < p < 1.

As an illustration, matching the individual probabilities at 1/4 gives **1/16 versus 1/8** for both pairs. The illustration uses a chosen cutoff. These numbers are not the unconditional probabilities in [Proposition A.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Statements.lean#L80-L89). That proposition specifies individual probabilities, locality and an exclusion rule for opposite colors. It does not promise independence of overlapping pairs. The change is separate from the earlier truncation estimate.

[Finite check](pairs.py) · [Results](pairs.log). The script checks the shared eligibility example, an additional neighborhood where eligibility differs, and a finite analogue of the matched probabilities. The continuous argument is given above.

## Note 217 · A distinction about degree

This is a scope check. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/logarithm.tex#L9-L15) studies the sum of exponents in a product of affine forms. Lean's [expectedDegree](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L77-L84) uses that same sum. The [lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L77-L80) applies to this number. On Boolean inputs [the sum only upper-bounds the Fourier degree](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Slicing/Experiment.lean#L19-L26).

Take four forms 2xᵢ − 1, one per coordinate. They slice all 32 edges of the four-dimensional cube and miss every vertex. Use the [coin rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/idea.tex#L83-L85) starting at 8. Each exponent from 0 through 8 has respective weight 1, 1, 2, 4, 8, 16, 32, 64, 128 out of 256. On a vertex, every even power is 1, so Fourier degree counts just the odd exponents.

The [exact calculation](degrees.py) checks all 6,561 exponent vectors and all 16 Fourier coefficients per vector. [Expected ordinary degree is 1,793/64 and expected Fourier degree is 85/64](degrees.log). The lower bound 61/8 exceeds even the maximum Boolean degree of 4. This confirms why applying that bound to Fourier degree would be incorrect. The formal definition is explicit, so this example is excluded from the findings total.

## Reproduce the checks

Run from this directory with Python 3.11 or later and Lean 4.34.1. No third-party Python packages are needed. The three standalone Lean checks use only the standard library. Adapted upstream code is covered by [the upstream MIT license](LICENSE-MIT).

```sh
set -eu
for f in check rectangle_certificate padding pairs degrees
do
  python3 -B "$f.py" > "$f.actual"
  diff -u "$f.log" "$f.actual"
done
for f in ClauseCopies Sampler OutputLengths
do
  lean -j1 -DautoImplicit=false "$f.lean" > "$f.actual"
  diff -u "$f.log" "$f.actual"
done
```

For the RAM proof, set SOURCE to the absolute path of an upstream checkout at the pinned revision. Compile the one dependency from source in an isolated environment.

```sh
set -eu
test "$(git -C "$SOURCE" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
export LEAN_PATH="$PWD/build"
mkdir -p "$LEAN_PATH/Shared/Complexity/Definitions"
shared="$SOURCE/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
module=Shared/Complexity/Definitions/WordRAM
(cd "$shared" && lean -j1 -DautoImplicit=false -o "$LEAN_PATH/$module.olean" "$module.lean")
lean -j1 -DautoImplicit=false ReadCount.lean > ReadCount.actual
diff -u ReadCount.log ReadCount.actual
lean -j1 -DautoImplicit=false Tape.lean > Tape.actual
diff -u Tape.log Tape.actual
```
