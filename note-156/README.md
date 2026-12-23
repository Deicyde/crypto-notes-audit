# Note 156 · The full difference between the two circuit budgets

The cost of answering an oracle question depends on which definition you use. The [paper, Section 11](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/algebrization.tex#L5-L15) charges j+1 for a question with j input bits. The [Lean definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Definitions/Oracles.lean#L28-L37) permits s gates and up to s input bits for each question. The authors [disclose this choice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/README.md#L45-L47). A budget b in the Lean model always translates to charged cost at most b(b+1).

**Can a different circuit compute the same answer more cheaply?** For one computable oracle the full conversion is unavoidable, simultaneously over a range of input lengths and budgets. This yields a strict inclusion between the two fixed-exponent size classes for every real exponent above one, all with the same oracle. Proposition 11.1 survives because Lean proves noncontainment against the larger class, and its conditional implication accepts the weaker premise.

## Smallest possible costs

For each input length n and width s satisfying

    n ≥ 128,     2n+1 ≤ s,     150s⁷ ≤ 2ⁿ,

the construction below has exact minimum Lean budget s and exact minimum paper cost s(s+1). The width s = n² satisfies these conditions at every n ≥ 128.

| At n = 128 and s = 16,384 | Minimum |
|---|---:|
| Number-of-gates and query-width budget | 16,384 |
| Cost charging for every input to every oracle gate | 268,451,840 |

The lower bound quantifies over every competing circuit at the given length. A circuit can depend on the entire oracle, including answers the particular evaluation never queries. Every optimal circuit under Lean's rule must use **all 268,435,456 incoming wires** at this example size. Each of its 16,384 gates has the maximum width and computes an oracle answer. Even a different optimal circuit cannot achieve the two-wires-per-gate estimate used for the charged convention in [the printed proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/algebrization.tex#L21-L24).

The exact figures use the paper's [free input and constant sources](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/definitions.tex#L8). The oracle is a specially constructed mathematical function. This result says nothing about practical costs of particular hardware.

## Constructing the target

Put t = s−1. On input x ask t questions. Each is a zero bit, the n bits of x, and a distinct index in binary padded to width s−n−1. Write y for the t answers in order. Ask one final question on a one bit followed by y. Its answer is the output.

All inner addresses are distinct and start with zero. Their answers form a table with R = 2ⁿ rows, each containing t bits. The final addresses start with one. Denote the answer at the address consisting of one followed by y by F(y). Each target input asks for F of its own row.

The construction uses exactly s gates, each an oracle query with s inputs. Inputs, constants and reuse of wires are free. This gives both claimed upper bounds.

## Why a cheaper circuit fails

Fix a circuit of charged cost at most T = s(s+1)−1. It can make at most t queries of length s. It may use other query lengths, ordinary Boolean gates and addresses computed from earlier replies. Consider all assignments of the oracle bits of lengths up to T. This finite set contains every reply relevant to the target or to this circuit. We count assignments directly.

### How often can it query the right address?

Fix every bit except a single input row y. Consider the ordered list of the circuit’s queries in the F region. If the execution reads k bits of its own row, counting repeats, the list has length m ≤ t−k. At least 2^(t−k) assignments of the row produce this same list. Indeed, keep all queried row bits fixed and change any others. Induction through the ordered gates preserves every query and reply.

Group row assignments by their list of F queries. Each group has at least 2^m members. At most m of them can occur as indices in the list. Since 2m ≤ 2^m, at most half the row assignments query their own target F(y). This calculation allows the list to depend on y.

### Can earlier tests help?

Repeatedly select the first input row that has neither been tested nor read by any earlier execution. Record the selected row, the rows it probes, the F queries it makes and its true target address. Each trial records at most s rows and s outer addresses.

Plan k trials with ks ≤ R and 4ks ≤ 2ᵗ. Among assignments passing the previous trials, replace the next selected row by an arbitrary spare t-bit string. Every earlier query and decision is preserved, so the row chosen for the next trial remains the same. Exchanging the row with the spare string twice restores both. Counting these pairs gives two bounds on the next selected row.

* At most one quarter have their target address among earlier exposures. At most ks of the 2ᵗ possible addresses have been exposed.
* At most one half query their target in the new execution, by the preceding calculation with all other bits fixed.

On the assignments in neither group, flip the true target bit F(y). This leaves every earlier record and the entire current execution fixed. It reverses whether the output is correct. Thus at most 7/8 of the survivors pass the next trial. Repeating gives a fraction at most (7/8)ᵏ correct everywhere. No independence of successive trials is needed.

## A single oracle at every supported pair

Assign pair (n,s) test number m = (n+s)²+n. Its integer square root is n+s, so subtracting the square of that root recovers n, then s. Different pairs get different tests.

There are at most 2ᶜ syntactic choices for the circuit, where c = 3T³. The encoding includes the gate types, Boolean functions, wire selections and output. Repetitions in the enumeration are allowed. Use k = 6(c+m) trials. Since T ≤ 2s² and m ≤ s⁶, we have

    ks ≤ 150s⁷ ≤ 2ⁿ,      4ks ≤ 2ᵗ.

This supplies both requirements for repetition. Since (7/8)⁶ < 1/2, summing over all descriptions bounds the fraction of assignments admitting any cheaper circuit by 2⁻ᵐ.

Each bad event is a Boolean test on a finite initial segment of the oracle. Order strings first by length and then lexicographically. Test m inspects the first 2^(T+1)−1 bits. Unused indices test false. To choose an infinite sequence avoiding all bad events, start with the empty prefix. After choosing i bits, consider the sum of conditional bad-event probabilities for the first 2i tests starting at 128. Compute each by enumerating the finite completions needed by the test. Choose the child prefix with the smaller sum, choosing zero on a tie. This cannot increase the sum over those tests, since the two child sums average to the parent sum.

Adding the next two tests raises the sum by at most

    Δᵢ = 2^(i+1) (2^(−128−2i) + 2^(−129−2i)).

The factor 2^(i+1) comes from conditioning on a prefix of length i+1. The bound halves at every step. The sum plus twice the next increase stays at most 1/2. Any bad event that held would eventually be included with all relevant bits fixed, contributing one full unit. This is impossible.

The chosen oracle therefore enforces the claimed paper lower bound. A Lean budget b < s would translate to paper cost at most b(b+1) < s(s+1), so it too is impossible. Computing the oracle by finite enumeration is extraordinarily expensive. No efficiency claim for that computation is needed.

## Consequence for Proposition 11.1

Fix a real k > 1. Set j = ⌈k/2⌉, a positive integer with j < k ≤ 2j. For sufficiently large n, the width s = 3nʲ is supported. Also

    3nʲ ≤ ⌊nᵏ⌋ ≤ n^(2j) < (3nʲ)(3nʲ+1).

The [formal size bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Definitions/Classes.lean#L17-L18) is exactly this floor. Use the target language of width 3nʲ with any fixed behavior at the finitely many unsupported lengths. A machine with oracle A can print and ask the questions in polynomial time because j is fixed. It only needs the integer j even if the real k is uncomputable.

The language fits Lean’s budget at all sufficiently large lengths and exceeds the paper budget at all those lengths. A charged circuit of cost b always fits Lean budget b. Thus the paper’s size class is strictly contained in Lean’s at **every real k > 1**. The oracle is the same, although the witness language can vary with k.

The polynomial unions remain equal by the general quadratic conversion. The [formal proposition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Statements.lean#L59-L64) excludes containment in the larger circuit class. That implies the exclusion for the smaller one. In the conditional part, the printed circuit premise implies the premise under Lean's budget, and the polynomial-size conclusion is unchanged.

This example does not give different truth values to the two whole-class containment premises of Proposition 11.1. In fact, taking width 3nʲ for an integer j larger than k gives a deterministic polynomial-time oracle language outside even the larger size class. Its minimum budget grows faster than nᵏ. Queries to A can be answered by a low-degree extension at Boolean inputs. These facts about the uniform oracle algorithm and the extension are arguments by hand. The empty-oracle results, including Theorems 1.1 and 1.2, are unaffected.

## What Lean checked

[Comparison.lean](Comparison.lean) imports the original upstream definitions. The charged circuit syntax is our formalization of the printed cost rule. The full proof uses one Boolean oracle for all admissible pairs. Its definition enumerates finite sets and chooses each bit by comparing exact rational counts. The proof concerns the resulting function. No table of this size was evaluated.

| Result | Checked proof |
|---|---|
| One finite algorithm for selecting the oracle bits | [Conditional counts and avoidance](FiniteChoice.lean#L333) |
| All charged circuits of bounded cost occur in the enumeration | [Completeness and injective descriptions](CircuitSyntax.lean#L434-L450) |
| Changing unread answers preserves a run, and every candidate is counted | [Trace and union lemmas](AdaptiveRows.lean#L76-L178) |
| Adaptive repetition with the 7/8 bound | [Choosing fresh rows](FreshRows.lean#L256) and [applying the count to the circuit](QueryCounting.lean#L520) |
| No cheaper circuit succeeds at any supported length and width | [Simultaneous lower bound](AllWidths.lean#L352-L387) |
| Exact optimal costs and all optimal circuits | [Minimum, numerical example and wire count](Comparison.lean#L788-L810) |
| Strict containment for every real exponent above one | [A language outside the charged bound at every sufficiently large length](Comparison.lean#L833-L866) |
| Polynomial union and both directions needed for Proposition 11.1 | [Equality and pointwise implication](Comparison.lean#L876-L916) |

The last implication assumes the two clauses of Proposition 11.1 at the given parameters. It holds the verifier, field, and space conventions fixed. It verifies the change of size measure alone. We did not rebuild the proof of Proposition 11.1 here.

## Reproduction

Start at the root of a clean upstream checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Use Lean 4.34.1 and set AUDIT to the absolute path of this audit repository.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build Shared.Complexity.Boolean.Basic MALowerBound.Definitions.Oracles MALowerBound.Definitions.Classes
lake env sh "$AUDIT/note-156/replay.sh" "$SOURCE"
```

The [runner](replay.sh) builds the seven files in a temporary directory and compares all 74 axiom reports with the [saved transcript](expected.log). With prebuilt dependencies you can also set LEAN_PATH and run the shell script directly. The first six modules use only Lean's standard library. The final module uses Mathlib and the original Lean definitions.
