# Note 175 · What a three-line refutation can force

**Theorem 1.1 stands.** A harder test of [the earlier finding](../../v1-audit/175/README.md) and [the named input check](../shared175/README.md) shows why a side may legitimately depend on one disputed bit. For each row in our example, exactly one side is unsatisfiable under both values of that bit. Yet in the paper's circuit model every small valid circuit can be forced to switch its answer on almost every row when the bit changes. This holds with fully consistent inputs. It is a limit on strengthening the conclusion, with no change to the defect count.

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/intro.tex#L13-L15) and [its Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Statements.lean#L13-L21) ask the machine to name **an unsatisfiable side** at the supplied assignment. [The circuit consequence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/reduction.tex#L74-L78) and [Lean's Interpolants](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Statements.lean#L32-L38) use the opposite bit convention. The circuit must give 1 if A has a solution and 0 if B has one. When neither has a solution, either bit is allowed. The machine's time includes input length. The circuit's size depends on proof lines and the number of variables, independently of formula length.

## One family of valid inputs

Choose any truth table f on n bits x. Use one more shared bit p. Form A from the unit clause p and a CNF for f(x). Form B from the unit clause ¬p and a CNF for ¬f(x). For each row x, put a clause false only on x into the side that should exclude x. Across the two sides there are 2ⁿ such clauses. The opposite units alone give a [three-line refutation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L29-L37). All n+1 variables are in the shared prefix.

| Guard p | A has a solution | B has a solution | Circuit output g(p,x) |
| --- | --- | --- | --- |
| p = f(x) = 1 | Yes | No | 1 |
| p = f(x) = 0 | No | Yes | 0 |
| p ≠ f(x) | No | No | Either |

For each x the unique side unsatisfiable under both guard values has label ¬f(x), taking A as 1 and B as 0. On that row a valid circuit either outputs f(x) for both values or copies p for both values. Copying p everywhere needs zero gates. This also explains why [discarding unused clauses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Interpolants.lean#L74-L95) is sound. A solution of an original formula remains a solution of its shorter version. The [final proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Interpolants.lean#L97-L118) uses exactly this direction. In this example the shortened formulas are the two units, and their separator must copy p.

## What every small circuit must do

Take any gate budget s and integer b with n+3+s ≤ 2ᵇ. Write L = (2b+4)s+b and suppose L < 2ⁿ. **There exists a single f for which every valid circuit of size at most s copies p on at least 2ⁿ−L rows.** The choice of circuit may depend arbitrarily on the formulas and refutation.

1. The [source circuit model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L12-L28) has free inputs and constants. The [binary basis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L114-L115) permits all gates of arity at most two. Pad to s slots, keeping earlier wires available. Two b-bit source indices and four truth-table bits cover each new gate. The output takes b bits. This gives a list of at most 2ᴸ functions covering all [InSize](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L69-L78) candidates.
2. For a candidate that copies p on k rows, at most 2ᵏ tables can make it valid. Each of the other rows fixes f(x) if any choice works. Thus all candidates with k < 2ⁿ−L cover at most 2ᴸ · 2^(2ⁿ−L−1) tables, at most half the total. A remaining table works simultaneously against every candidate.
3. For this same table neither possible fixed tie bit t works at size s. If g always gave t when neither side has a solution, then g(¬t,x) = f(x) for every x. Substituting the constant ¬t for the guard costs no gate. This would yield a valid candidate independent of p, contradicting the bound.

For instance n = 40, s = 1,000,000 and b = 20 give L = 44,000,020. At most 0.0041% of rows can have an answer independent of the guard. More generally, the [source bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Definitions.lean#L19-L35) for three lines and n+1 variables is 2ᶜ(n+3)ᶜ. For each fixed c this makes L polynomially bounded in n with the least sufficient b. This is an existence result using long formulas. It supplies no lower bound on running time as a function of their encoded length.

## How often must both answers occur on ties?

A second family rules out the explanation that a circuit need only depart from a fixed tie convention on a few exceptional rows. Add one more shared bit q. For each x put f(x) on row (0,x) and its complement on row (1,x). Each pair has two ties, one for each p. Take n+4+s ≤ 2ᵇ and L < 2ⁿ, with L = (2b+4)s+b as before. There is a single paired table such that **every** valid size-s circuit outputs each possible bit on at least 2ⁿ−L of the 2^(n+1) ties. In particular, at any fixed polynomial gate budget, both possible tie answers occur with frequency approaching one half as n grows.

For a circuit g on the paired inputs, take the two functions

    g₀(p,x) = g(p,0,x)
    g₁(p,x) = ¬g(¬p,1,x).

Whenever g is valid for the paired table, both functions are valid for f. Use **one candidate per circuit**. On row x, choose g₀ if it fails to copy p on that row. Otherwise choose g₁. This choice uses only g and x. It is independent of the supplied guard and of f. The candidate is a function used for counting and need not have a small circuit. It copies p on a row exactly when both g₀ and g₁ do.

The list of candidates still has length at most 2ᴸ. Apply the counting argument to this list. On at least 2ⁿ−L pairs, the original g must copy p for both values of q. The tie is at p = ¬f(x) when q = 0 and at p = f(x) when q = 1. Thus each such pair contributes one tie of each output. The theorem `paired_ties` exhibits a list of distinct x witnessing this bound, with the two tie inputs for each index. This is a second test of the same limit on tie conventions.

## Where the earlier named-input issue ends

The [named variant](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Sanity.lean#L208-L224) allows a list containing both (p,0) and (p,1). No assignment extends both pairs. The [first occurrence rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Renumbering.lean#L34-L41) still resolves the name in a particular way. Neither this rule nor the theorem asks for a common answer under both resolutions. A consistent list or a function on a prefix supplies just one value. On any domain where at least one side is guaranteed to have a solution at each supplied assignment, the refutation excludes two simultaneous solutions because the private variables are disjoint. The existing output is then uniquely forced with exactly the same resource bound. The extra promise is needed only to infer uniqueness on that domain.

There is a separate reason to distinguish the machine and circuit questions. Consider a hypothetical algorithm that receives one unresolved guard and must give a side unsatisfiable under both resolutions whenever one exists. Even with three proof lines, polynomial time in the full input length for this promise problem is equivalent to polynomial-time Boolean satisfiability. The following reduction is by hand.

* For a CNF, take the two restrictions fixing the next variable to 0 and 1. Give them disjoint private names and attach opposite unit guards, keeping the three-line proof. If exactly one branch still has a solution, the algorithm must name the other branch. Keep the branch it did not name.
* If both have solutions either choice works. Run only up to the assumed polynomial bound, choosing arbitrarily on timeout or malformed output outside the promise. Starting from a satisfiable input, a solution survives at each step. Verify the final assignment to reject every unsatisfiable input. Renumbering the variables densely keeps the encodings polynomial in length.
* Conversely a satisfiability algorithm can check both sides leaving the guard free. A fixed tie convention on fully specified inputs would also decide satisfiability. Put the test formula on the side named in a tie and put an empty clause on the other side, which gives a one-line proof. With no shared variables the answer distinguishes satisfiable from unsatisfiable.

These reductions concern extra output requirements. They assume no separation of complexity classes and give no counterexample to the paper's algorithm.

## Reproduction and limits

From this directory, with an upstream checkout containing the pinned revision, run

```sh
sh replay.sh /path/to/crypto-notes
```

[The extractor](extract.py) reads the source declarations from Git. [Guard.lean](Guard.lean) checks the formulas, variable indices, proof, the original SatisfiableAt relation, the two alternatives for each row, the tie identity and the finite counting argument. [CircuitCount.lean](CircuitCount.lean) covers every original binary circuit by induction over its gate indices, including nullary gates, repeated wires and padding. It checks the bound, constant substitution and the simultaneous conclusion in `strong`. The [runner](replay.sh) checks [47 axiom reports](expected.log) under Lean 4.34.1 and Std.

The link from occurrence bounds to the [Finset of variables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Expansion.lean#L11-L13) is by inspection. Each row clause uses every x coordinate, the units use p and the `variables` lemma excludes larger indices. The source's refutation and solution predicates are used directly. The surrounding Finset structure, the asymptotic substitution, the algorithmic reductions and the upstream compilation are outside the Lean replay.
