# Finding 67 · When fixing variables increases all five reported sizes

**A single predicate has reported size zero in all five models. Fixing some of its variables raises the five numbers to 4m, 4m, 2m, 2m and 4m, for any positive m.** The same example makes two related counts reset to zero on an infinite block. These effects require infinitely many input positions. Both main theorems use finite inputs.

## Exactly when a reported size is zero

The [five definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L119-L142) accept an arbitrary index type I. Their comment says the candidate sets are never empty. The [attainment theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L43-L54) explicitly assumes a finite I.

Say that a finite set of positions J **determines** f if two inputs agreeing on J always have the same answer. For *every* index type, and every field in the arithmetic and span models, the complete classification is

| Predicate | Each of the five candidate sets | Each reported minimum |
|---|---|---:|
| Constant | Contains 0 | 0 |
| Nonconstant, determined by some finite J | Nonempty, omits 0 | Positive and attained |
| No finite J determines it | Empty | 0, unattained |

**Necessity.** A [network](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L16-L23) has finitely many edges. The [literal labels](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L49-L85) therefore inspect finitely many positions. Agreement there fixes the available graph, hence reachability, path parity and the sum of path weights. A [span program](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L93-L117) has finitely many rows even if the ambient coordinate set is infinite. Agreement fixes the available rows. Zero labels force a constant answer in every case.

**Sufficiency and exact size.** If J determines f, take the truth table on J by fixing the other bits to zero. The [finite attainment proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Models/LeastSizes.lean#L45-L71) gives all five programs. Reading those same labels on I computes f. Conversely any program on I can be restricted to J by deleting items whose outside literal becomes false and removing the labels of items whose outside literal becomes true. This preserves the available paths, their weights and the available vectors, and never increases the charged size. Thus **each minimum equals its finite-table counterpart**. For a constant true or false program one may use a single unlabelled edge of weight one or no edge, respectively, between distinct terminals. For span programs use no rows and a zero or nonzero target.

Counting individually influential bits alone misses the distinction. The predicate “infinitely many ones” does not change under *any* finite edit, yet no finite set determines it. All its restrictions leaving finitely many bits free are constant. All five global zeros are unattained. This contrasts with the following example where the finite restrictions grow arbitrarily expensive.

## An exact reversal under restriction

Take two infinite bit strings x and y indexed by the natural numbers. Accept when x = y. Any finite list of labels misses a pair, so flipping one bit of that pair breaks equality invisibly. Now fix all bits from position m onward to zero. Write Eₘ for equality on the remaining m pairs.

| Model | Infinite equality as reported | Eₘ, exact minimum |
|---|---:|---:|
| RS, reachability with cycles | 0 | 4m |
| NBP, acyclic reachability | 0 | 4m |
| ParityBP, odd number of paths | 0 | 2m |
| AP, nonzero weighted sum over any field | 0 | 2m |
| SP, span membership over any field | 0 | 4m |

Each of the 2m bits can break an accepting input when flipped. Every program must read each bit. For RS, NBP and SP, adding available items preserves acceptance. For either value b, start with all bits set to b and flip a single one. To lose acceptance some item labelled by that bit equal to b must have disappeared. Hence both labels for every bit are necessary.

For m = 0 equality is constant true. For m ≥ 1 the following constructions attain the bounds.

- **Reachability.** In series for each pair put two parallel paths of length two, testing 00 and 11. Exactly one survives in each stage of an equal input.
- **Span.** Use the same graph. For an edge from u to v use the row eᵤ−eᵥ with its label. The target is the difference of the terminal basis vectors. A surviving route telescopes to the target. If a stage fails, the terminals are disconnected even in the undirected graph. Summing coordinates over the source component annihilates every available row and gives one on the target, over every field.
- **Parity and arithmetic.** Each stage has two labelled edges for the two bits being one and one unlabelled edge, all parallel. The number of paths through it is 1+xᵢ+yᵢ, odd exactly for equal bits. Give the unlabelled edge weight −1 and the others weight 1. The weighted sum xᵢ+yᵢ−1 is nonzero exactly for equal bits, including in characteristic two. In both models the stage results multiply.

The same numbers hold if the restricted predicate is still presented on infinitely many positions with the tail ignored. Thus the failure of monotonicity does not require changing the input type. A size of infinity for an empty candidate set would avoid this reversal.

## How the problem propagates to block counts

The unrestricted [subfunction count and block sum](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Method.lean#L16-L38) and [rectangle cover number](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Method.lean#L42-L53) have a related issue. On any block Y, freeze the bits outside Y in all possible ways. The resulting predicates on Y are the distinct rows. The count uses `Set.ncard`, which returns zero for an infinite set. The cover number uses the least natural size of a cover of the accepting entries by rectangles, again returning zero for an empty set of candidate sizes.

For r ≥ 1 the product test accepts a row at r columns when it accepts all r separately. It has the same number of distinct rows as the original, since repeating one column r times recovers the original test. A cover by N rectangles allows at most 2^N distinct rows, each determined by which rectangles contain its row index. Conversely finitely many distinct rows suffice for a finite cover, with one rectangle for each nonempty row pattern. Thus a zero cover number for r ≥ 1 means either **no accepting inputs** or **infinitely many row patterns**. For r = 0 the predicate on columns is always true and one rectangle suffices.

For the infinite equality predicate this can be seen exactly.

| Block Y | Actual patterns | Reported count | Reported cover number, r ≥ 1 |
|---|---:|---:|---:|
| m positions of x | 2^m+1 | 2^m+1 | 2^m |
| All positions of x | Infinitely many | 0 | 0 |

In the first row, any mismatch outside the block gives the zero pattern. Otherwise the required m-bit string is prescribed by y. Each of the 2^m nonzero rows accepts a different single column pattern, and in the product test that pattern must repeat. No rectangle can cover two diagonal entries without covering a forbidden cross entry. The same argument for all positions gives an infinite identity matrix.

In particular, for m ≥ 1, choosing m disjoint single-position blocks of x gives **m(√(log₂ 3)−1) > m/4** since 3¹⁶ > 2²⁵. Every size in the [printed bound (4.2)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/models.tex#L29-L33) reports zero here. Dropping the finite-index assumption from [the Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L63-L66) would therefore make that lower bound fail by an unbounded amount. The actual statement includes the assumption.

## What happens in the paper's finite families?

The [two introductory theorems](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L25-L39) quantify directly over actual programs. The first uses words indexed by finite sets. The second uses k-by-k matrices and [counts occurrences directly](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L144-L165). The [program comparisons](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L56-L66), [families of separating examples](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L155-L182) and [cover ceiling](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L225-L231) all use finite domains. The [cover lemma that allows arbitrary index types](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L81-L84) starts with a specific finite network and concludes that a cover exists. Our infinite equality predicate cannot enter through it.

There are useful checks at the endpoints of the [two Boolean families](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Functions.lean#L17-L38).

- At b = 0 both sets of variables are empty. Each has exactly one assignment. The equal-words test is false because there is just one word. The table test is true because both words compared are empty. All ten minima are attained at zero.
- At b = 1 the equal-words test compares two words of **two bits each**. This is E₂, so its five sizes are exactly **8, 8, 4, 4, 8**.
- At every b ≥ 1 all bits in each family are individually necessary with both possible starting values. For equal words make one duplicate pair involving the chosen word and leave its one-bit neighbor unused. There are enough distinct words since the alphabet has size 2^(2b). For table lookup fix the address to the relevant entry. A data bit can break the tested equality. An index bit can redirect the lookup to a different table word. An address bit can switch between a matching and a mismatching pair. In each construction one can arrange either starting value.

Consequently AP and parity size are at least the number of bits and RS, NBP and SP require at least twice that number. The elementary bit bound for AP even beats the [two explicit 0.27 estimates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L86-L99) for small b.

| Family, with M = 2^b | Number of bits | First b where the printed AP bound exceeds it |
|---|---:|---:|
| Two equal words | 2bM | 7 |
| Table lookup | b(1+3M) | 8 |

For b ≥ 1 compare 0.27√(M−1) with 2+1/b in the first case and 0.27√M with 3+1/M+1/b in the second. The left sides increase and the right sides decrease. Squaring at the two adjacent integers settles each crossover. The apparent zero on impossible predicates never supplies the paper's finite lower bounds.

## Reproduction

Run `lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Minima.lean` and `python3 -B minima_checks.py`.

[Minima.lean](Minima.lean) proves the necessary-label implications for arbitrary finite lengths, the two infinite counterexamples at every cutoff, the impossibility of a finite rectangle cover or a finite row list for infinite equality, and the integer comparison for three patterns. [Axiom report](Minima.log).

[The Python checks](minima_checks.py) enumerate the small inputs, inspect all necessary polarities, check the arithmetic and parity constructions and identity rows through seven pairs, and compare the two bounds by integer arithmetic through b = 512. [Output](minima_checks.log). The connections to the five models, the size upper bounds and the general counting arguments are written proofs. These checks do not recompile the upstream Mathlib project.
