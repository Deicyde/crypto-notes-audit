# Note 187 · Can one RAM program cover isolated successes?

[Finding 17](../../FINDINGS.md) · [Original example](../../main-theorems/Main-theorem-review.md#2-the-reduction-statement-permits-a-solvers-only-successful-size-to-be-skipped) · [Circuit analysis](../circuit187/README.md) · [Lean reports](expected.log)

**Yes, with a bound on the incoming program's description.** For the full exponent theorems, one fixed answer program works beyond one common cutoff for every locally successful solver whose description fits a small positive multiple of log₂ n bits. The incoming solver may change arbitrarily at every length. It can fail at every other length. This substantially narrows finding 17. It is a consequence of the full family of statements, including their strict slack. It does not follow by moving quantifiers inside a single instance of `Reduces`.

Here is a concrete consequence for [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L18-L26). Fix 0 < ε ≤ 1, ε′ < ε/6 and the worst-case integer bound N^c. There are δ > 0, **one** randomized RAM D running in at most ⌊N^(2−ε′)⌋ steps eventually and **one** N₀ such that for every N ≥ N₀, writing n = ⌊N^(1/3)⌋,

* if **any** machine with at most ⌊δ log₂ n⌋ description bits, at this n alone, always runs in at most ⌊n^(2−ε)⌋ steps and finds a zero triple in uniform integers from [−n³,n³] with probability at least n^(−δ),
* then D decides worst-case 3SUM at N with probability at least 1−N^(−5) **on each input**. D never reports yes without a witness.

The input machine must halt within budget on every valid input and every random tape and return a legal optional increasing triple. The score is unconditional. We count both the instructions and the word-size factor in a fixed, direct binary encoding with individually delimited fields. The program need not be supplied to D. Any fixed program eventually fits, but a success can still occur before it fits. The [bit-probe lower bound](../probes187/README.md) concerns **constant** success at the exact linear endpoint.

## What the result covers

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/tex/statement.tex#L5-L20) asks for an efficiently sampled procedure with fresh oracle calls. [Theorem 5.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/tex/statement.tex#L37-L45) and [Theorem 7.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/tex/graphs.tex#L9-L15) give finite cost formulas. The [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L107-L114) fixes an incoming algorithm A, then permits an answer B and an eventual cutoff depending on A. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Models.lean#L56-L80) uses this order. The authors [describe the distinction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/README.md#L60-L76). The earlier isolated-success example remains correct about a particular B. It cannot rule out a better B.

Fix the original group sequence, exponents, link ι, worst-case task and constants, with all the hypotheses of the respective full theorem. Let θ be the incoming time exponent and x the success exponent. Put n = ⌊N^ι⌋. For every requested exponent τ strictly above the corresponding threshold h, the same conclusion as above holds with incoming time ⌊n^θ⌋, score ≥ n^(−x) and answer time ⌊N^τ⌋. The code allowance δ is positive and may depend on the slack.

| Formal statement | Incoming task | h |
| --- | --- | --- |
| [Theorem 5.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L92-L123) | Any of the five list tasks, θ ≥ 1 | 2 max(1, ιρ) − ι(2−θ−2x)/2 |
| [Theorem 7.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L131-L137) | Planted triangle recovery, θ = 3−ξ | 3 − ι(ξ−4x)/2 |
| [Remark 7.8](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L161-L167) | Planted k-clique recovery, θ = k−ξ | k − ι(ξ−(k+1)x)/2 |

The list cutoff can cover all eligible task types at once, including **all** target-search capacities. The divisibility condition for planted decision stays in force. For all-edges triangles success means the **entire** answer matrix is right. The graph statements keep the thin product hypothesis. This argument does not verify shortest-path outputs.

## Encode a solver choice in a length

Picking a uniformly random short program would suffice for the nonnegative search scores. It fails for a signed distinguishing advantage because other programs can cancel it. Instead give each choice its own length in one application of the formal theorem.

Let k = 3 for lists and triangles, and the number of parts otherwise. Choose a sufficiently small rational 0 < δ < 1. For n ≥ 1 let

    K(n) = 4 · 2^⌊δ ⌊log₂ n⌋⌋
    m = n K(n) + i,       0 ≤ i < K(n).

Use binary strings in length order, then lexicographic order. There are fewer than K(n) strings of length at most ⌊δ log₂ n⌋. Blocks are disjoint. Given m ≥ 4, binary search for the greatest n with n K(n) ≤ m. If i ≥ K(n), use a default solver. Even in a gap, n K(n) ≤ m < 2(n+1)K(n). In particular m = Θ(n^(1+δ)).

For the fixed source group of order P(n), set

    P′(m) = P(n) K(n)^k.

Give the finitely many smaller m legal dummy orders of the required shape. For XOR add k log₂ K(n) coordinates. For residues take reduction modulo P(n). These are surjective group maps with equally sized fibers. The [order hypotheses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L81-L90) are preserved. Indeed n^(k−o(1)) ≤ P(n) ≤ n^(ρ+o(1)) and ρ ≥ k give m^(k−o(1)) ≤ P′(m) ≤ m^(ρ+o(1)), including the gaps, in the [original sense](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/LinearAlgebra/Definitions/Growth.lean#L25-L28). Multiplication by a power of two preserves the exclusion of multiples of three.

The order program can print P′(m) in O(m) time. Recovering n and K uses polylogarithmic time with exact integer operations. Run the fixed order program on the one-word input [n]. Its word width is O(log n) with a fixed constant, so a fixed larger host factor suffices. Mask results to the simulated width, handle shifts past that width separately and use a disjoint direct-address memory region. Each step takes constant time. Its eventual O(n) bound leaves room for the final multiplication. The algorithm computing the order must be fixed here.

## One solver on all these lengths

At m, project the data to the smaller group and keep the first n positions in each part. Run the decoded program i with the **original** length header n, original bit encoding and original word width. Choose a rational timeout exponent q with θ < q < θ+δ. Stop after ⌊n^q⌋ steps and replace malformed codes, timeouts or illegal answers with a valid default. A successful local machine is unaffected. Re-encode indices at length m. For [target search](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L128-L139), choose the combined capacity ⌊n^q⌋ and pad the valid list of guesses with absent entries. The incoming capacity need not be computable or given as a parameter. Each guess needs at least one print instruction, its width is determined by n, and the printed length reveals the count. Preserve each legal guess even for varying capacities.

Here is the score calculation using the [actual laws](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L89-L125).

* Uniform search loses nothing. Uniform entries project to independent uniform entries. For Theorem 1.1 use P(n) = 2n³+1 and take the [centered representatives](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Sums/Integers.lean#L16-L30) before calling the integer solver. Integer zero implies modular zero. This is the same direction of comparison as in [the source proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Introduction.lean#L15-L35).
* For a planted list, the chance all three indices survive is C(n,3)/C(m,3). For a planted clique it is (n/m)^k. Conditional on survival the hidden positions are uniform in the smaller problem. Sample all but one constrained entry independently, then force the last entry to make the sum zero. This sampling commutes with the projection. Recovery therefore retains at least this fraction of the original score. The same lower bound holds for search with a random target generated by a hidden triple.
* For planted decision, if the triple misses the retained list, force **one omitted summand**. Every retained entry is then independently uniform. For decision with a target, one omitted summand makes the target independently uniform conditional on the retained data. In both cases the missed part contributes exactly the baseline acceptance probability. Subtracting that baseline leaves the survival fraction times the signed advantage. There is no mixture of different programs at the same length.

For n ≥ 4 the triple fraction is at least (n/(2m))³. Thus a qualifying score at n implies score ≥ m^(−x′) at its slot for all sufficiently large n, with x′ = x+(k+1)δ. The spare δ absorbs fixed constants.

### Worst-case running time

The [wire formats](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L34-L77) put one bit per input cell after the length header. All valid inputs take O(m^d log m) bits for d = 1 for lists or 2 for graphs. We have θ ≥ d. Compute the projected query and its exact scale. A direct code of length ≤ ⌊δ log₂ n⌋ has every literal, register number and factor bounded by n^δ. Extra slots can be ignored. The [simulated word](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L18-L47) therefore has O(n^δ log n) bits. The host can simulate each [instruction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L12-L96) in O(n^(2δ) polylog n) time. Use schoolbook arithmetic and division on bit arrays, including the specified zero-divisor behavior, modular arithmetic, and zero for overshifts. Use binary tries for registers and memory. Each trie stores only touched locations, with absent words zero. Ignore reads past the input by returning zero. Draw each simulated bit from the low bit of an independent fresh host word. This gives the exact law. Use a fresh root on each run and a sufficiently large fixed host factor for timers, indices and the polynomial total of allocated cells. A halted configuration stays put.

Thus simulation, validation, padding and output take at most ⌊m^(θ+5δ)⌋ steps eventually on **every** input and tape. Polynomial cutoffs with rational exponents can be floored exactly by integer powering and binary search. At finitely many exceptional lengths define the abstract algorithm arbitrarily. The [time predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L67-L79) requires exact realization only eventually.

## Transfer back to the original length

Choose rational s with h < s < τ, then δ so small that the threshold with θ+5δ and x′ is below s and

    (1+δ)s + ιδ < τ.

In the graph cases decrease ξ by 5δ. The other hypotheses are unchanged. For ι > 1 the only cases are lists and h ≥ (2ρ−1/2)ι > 3, so direct enumeration already suffices. Otherwise the integer link ⌊M^ι⌋ is unbounded with steps at most one. For every occupied slot m choose the smallest M ≥ N with ⌊M^ι⌋ = m. It exists, is Θ(N^(1+δ)) and is computable in polylogarithmic time since ι is rational.

Apply the full theorem **once per eligible task type** to the combined solver and P′, with output exponent s. Its existential answer has a single fixed realizing machine B. Clock B at ⌊M^s⌋ steps and treat invalid results as zero bits. At large lengths this preserves its output law. The cutoff for its time and correctness is now independent of i. At any good slot, B is correct on every input of length M with error at most M^(−5). At bad slots it may give arbitrary answers. To combine slots without knowing which one works, use the verification below.

For [the three-list and graph outputs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L41-L65), pad each part from N to M by repeating an entry. Apply the substitution at **both** endpoints of every edge. Re-encode integers with the new offset M^c and extend XOR vectors by zeros. Crop the triangle answer to the original rows. No witness is created by duplication, and every original witness survives. For one-list problems first make three disjoint color classes as described below. Use the three-list theorem with exactly the same threshold.

Run the verified version of B on every slot, taking the logical OR for each output row. There are O(N^(ιδ)) slots and finitely many task types. Each costs O(M^s polylog M) including verification, since h ≥ 2−1/(2ρ) > 1 for lists, h > 5/2 for triangles and h > (k+2)/2 for cliques. To see the list bound, split at ιρ = 1. Thus construction and output fit the original strict time budget. A **single good slot** gives error ≤ M^(−5) ≤ N^(−5) for the whole output. Bad slots cannot make a false positive. Taking the maximum of finitely many cutoffs proves the claim.

For Theorem 1.1 take ι = 1/3, ρ = 3, θ = 2−ε and x = δ. The inflated threshold becomes 2−ε/6+5δ/2. Taking s = 2−ε/6+3δ and δ sufficiently small gives both strict inequalities with τ = 2−ε′. This strengthens its constant-success premise in a direction the earlier counterexample does not test.

## How to verify a decision without already knowing its answer

At size M consider a relation W of witnesses in [M]^a. For three lists a = 3 and for a k-clique a = k. For the all-edges output use one relation per row (u,v), with a = 1 for the third vertex. Testing if W meets a box of subsets is a same-size query. Duplicate one retained index per part to refill the part, skipping empty boxes. For triangles restrict only the third part. One query covers all rows.

1. In each coordinate independently, for each ℓ from 1 to ⌈log₂(2M)⌉ include every index independently with probability 2^(−ℓ) by testing ℓ fair bits. Try every product of those masks. For a nonempty W consider the projection onto the next coordinate of the tuples surviving all earlier choices. If there are w live symbols, some D = 2^ℓ satisfies 2w ≤ D < 4w. The number X retained at that rate satisfies

       Pr[X=1] ≥ E[X] − E[X(X−1)] = w/D − w(w−1)/D² ≥ 1/8.

   Select this rate only in the analysis, before looking at this coordinate's fresh masks. Conditional on every previous step succeeding there is a surviving tuple. After all coordinates the chosen box has exactly one witness with probability at least 8^(−a). The algorithm tries that box among all products. Repeat independently 12·8^a·⌈log₂ M⌉ times. The chance a particular positive row never gets an isolating box is at most M^(−12).
2. Within every box ask, for each coordinate and bit, whether a witness remains when that bit is required to be one. With a unique witness, the answers are its binary expansion. Check the decoded tuple directly against the original data. Reject invalid indices. Set an output bit only after a valid check. Multiple witnesses or erroneous decisions can never cause a false positive.
3. Use three fresh runs of B per query and take a bitwise majority. On a good slot, two correct whole answers suffice. The chance of a wrong matrix for one query is at most 3M^(−10). Condition on the masks, which fix all questions independently of B. For fixed k there are only polylogarithmically many questions, hence at most M eventually, **shared across all rows**. A union bound over at most M² rows and M questions gives error at most M² M^(−12) + 3M M^(−10) ≤ M^(−5). No independence between rows is needed.

For the [one-list convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L11-L19), try every pair of bit positions of the original indices and each of the 81 maps from two bits to three colors. A first bit separates two of the indices. A second separates the third from the index with which it agrees. Some map assigns three different colors. Skip empty classes, then pad each class to the required length. Distinct classes enforce distinct indices. For a yes instance fix **one** separating coloring for a witness in the analysis. The OR across colorings needs no extra error allowance.

## Can the answer program also ignore the incoming parameters?

Yes for a fixed output format (including c and k) and a fixed rational budget r > d. There is a universal verifier Uᵣ with eventual time ≤ ⌊N^r⌋ that succeeds whenever **any fixed answer program** of strictly smaller exponent succeeds at this length with the required worst-case score, once N is sufficiently large for that program. Use three-list answers for the one-list conversion. This gives the same Uᵣ for all the parameter choices above with h < r. The common **incoming** cutoff and the allowed description constant δ can still depend on those parameters.

Enumerate all answer machines of at most ⌊log₂ log₂ N⌋ bits, skipping malformed strings. There are O(log N) candidates with word widths O(log² N). Simulate each in the verification above with a per-run timeout ⌊⌊N^r⌋/L^C⌋ for L = ⌈log₂(N+1)⌉. Use the actual query header and recompute its scale, even when changing the input format. Replace unsuccessful runs by arbitrary answer bits. The same simulator now has only polylogarithmic overhead. For some fixed b the entire work is O((N^r/L^C + N^d)L^b). Choose C > b+1. The overhead exponent can be chosen independently of C, since computing L^C for fixed C changes only constants. Every fixed faster answer eventually fits. Apply this to the three-list or graph answer just constructed with an intermediate time exponent strictly below r. For an arbitrary real τ one can choose a rational r strictly between h and τ.

**Limits.** This proof does not supply a cutoff uniform over unbounded program descriptions. A fixed finite program only enters the growing description allowance eventually. Nor does it recover the paper's oracle sampler, its exact size dependence or an effective start date. Verification here prevents false positives on the specified decision problems. No claim is made about the direction of error for other intermediate problems.

## Reproduction and scope

Run from the audit checkout with Lean 4.34.1 and Python 3.10 or later.

```sh
sh audit-dec27/programs187/replay.sh
```

* [Extraction.lean](Extraction.lean) proves the finite projection, padding, bit recovery, witness aggregation and separation steps for abstract relations.
* [Counts.lean](Counts.lean) checks the isolation estimate given the two moment identities, majority and union-bound arithmetic, and cutoff composition for a fixed family.
* [Dispatch.lean](Dispatch.lean) checks block disjointness, no skipped link values under the indicated step conditions, the signed mixture identity, a lower bound on triple survival, elementary summand identities and the order of quantifiers in the common cutoff step.
* [check.py](check.py) enumerates 49,152 relation/box pairs, tests exact small planted and target laws including every missed hidden triple, and exercises the remaining finite constructions. See [calculation output](check.log) and [20 axiom reports](expected.log).

These are standalone Std lemmas and small exact calculations. The machine implementations, asymptotic costs, distribution arguments and deduction from the original theorem family are **written mathematical arguments**. The Lean files do not import the source or verify a compiled RAM interpreter. For comparison, the [circuit recheck](../circuit187/README.md) uses the original Lean definitions directly.
