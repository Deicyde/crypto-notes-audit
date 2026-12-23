# Finding 16 · The missing condition changes the minimum verifier width

[Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L32) asks whether a machine accepts within a time limit t. A certificate must pass every test. The [paper's machine model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L23) requires the extra arguments to fit. The two [Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L64) only ask for an answer in time and the stated equivalence. The [original finding](../../main-theorems/Main-theorem-review.md#1-a-verifier-can-lose-its-time-bound-and-its-test-name) used machines that always reject.

**The omission changes the least possible word width even for a fixed computation that accepts some inputs and rejects others.** Let λ be the number of bits of the input length n. The machine has cλ bits per word, where c is a positive integer. Lean calls c the machine’s `factor + 1`. For every integer d ≥ 3 the minimum c for the example below is 2 under the library theorem and d with the missing fit requirement. The difference is unbounded as d varies. Each fixed d still gives logarithmic word width.

| Time limits | Minimum c as written | Minimum c with all arguments accessible |
|---|---:|---:|
| n ≤ t ≤ n³ | 2 | 3 |
| n ≤ t ≤ n⁴ | 2 | 4 |
| n ≤ t ≤ n¹⁰⁰ | 2 | 100 |

These are minima over **all** verifier programs and constants for the example. The lower bounds already hold if t must be a power of two. The matching constructions handle every integer t in range.

## The program and the two minima

The [three-instruction source](ThirdCell.lean#L12-L28) reads the third input word and prints it. The theorem asks whether it prints the single word 1 within t steps. At n = 2 there is no third word, so the answer is always no. At every larger n the answer is yes exactly when that word is 1.

1. **Why 1 fails.** Consider the inputs `[0,0,1]` and `[0,0,0]` with t = 4. A verifier sees `[n,t] ++ x ++ y ++ [u]`, with certificate y and test name u. Both arrays begin with `[3,4,0,0]`. If c = 1, the only addresses are 0 through 3 and even the time word 4 reads as 0. The differing input word is at address 4. The arrays have equal length for the same y and u. The [whole execution](ThirdCell.lean#L30-L44) is identical for every program and every step count. A certificate for the yes input would pass every test on the no input.
2. **Why 2 works as written.** A [ten-instruction verifier](ThirdCell.lean#L16-L19) checks that n exceeds 2 and the word at address 4 equals 1. It returns the right answer for every y and u. The certificate constant is 1 and the time constant is 10. Both are positive. Reading just the original length and the third word suffices. Lean checks [all admissible inputs and times](ThirdCell.lean#L199-L232).
3. **Why the repaired version needs d.** Choose n = 2ʲ with j ≥ d and t = nᵈ. If c < d then c(j+1) ≤ jd, so the word representing t = `2^(jd)` reads as zero. This argument [applies to every program](ThirdCell.lean#L384-L404). Preserving the time alone forces c ≥ d.
4. **Why d works with the repair.** The same ten instructions work at this width. With certificate constant 1 the certificate length m is at most t. Since n ≥ 2 and d ≥ 3, the total array length n + m + 3 is at most n + nᵈ + 3, which is strictly below (n+1)ᵈ ≤ `2^(cλ)` for c = d. The length, all addresses and all values fit. The [sharp bound](ThirdCell.lean#L405-L415) combines the two lower and two upper bounds.

## What every narrowest verifier loses

Take n = 3, d = 4 and t = 64. These satisfy 3 ≤ 64 ≤ 81 with a power-of-two time. Every verifier attaining the minimum as written has 4 bits per word. The original computation accepts `[0,0,1]`, so some test has to print 1. This forces a positive certificate length and hence a positive certificate constant. Since log* 64 ≤ 4, there are at least 16 certificate words.

On this input, loading the time returns **0**. The first five cells hold n, t and the three input words. Addresses 5 through 15 can hold only 11 of the 16 or more certificate words. Changing any of the remaining words and the test name together leaves [every program’s execution unchanged](ThirdCell.lean#L255-L279). This applies to [every minimum-width witness](ThirdCell.lean#L416-L435), including programs quite different from the ten-instruction construction.

The loss grows with the input. Fix any integer q ≥ 1. At n = 2ʲ with j ≥ 16qd and t = nᵈ the certificate has **more than q times as many words as the machine has addresses**. Fewer than one in q certificate words can be reached. For every minimum-width verifier, its acceptance condition is equivalent to guessing only the addressable prefix, filling the rest with zeros, and running **just test 0**. The [prefix argument](ThirdCell.lean#L480-L554) preserves the array length, including how the length instruction behaves. The [asymptotic result](ThirdCell.lean#L556-L598) uses the actual iterated logarithm and certificate length.

## What this changes

Theorem 1.3 quantifies over the verifier. The example separates the guarantees on that witness. A larger multiplier is allowed, and the upstream construction already chooses enough room. The [main separation proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L86-L115) uses the acceptance equivalence and the time bound. The width calculation gives no counterexample to that proof, and it gives no general way to remove test names for other computations or wider verifiers.

## A different nonconstant program in the in-memory model

The [in-memory example](FirstCell.lean) accepts exactly when the first input word is zero. It loads that word into register 4 and compares it with the unused register 5, which is zero. The machine is at its accept or reject instruction after two steps. The verifier uses these same instructions. They work even at the minimum possible multiplier, 1, since the first memory cell is available and neither instruction needs the extra registers.

The exact change is therefore **1 to d** at every exponent d ≥ 3. The positive certificate and time constants in both constructions are 1 and 2. Just preserving the time for all admissible powers of two requires multiplier d. The same two instructions work at that width, with room for all arguments.

## The two repairs

[The library proof](FitsLibrary.lean) keeps the original verifier and exposes the room estimate that its construction already supplies. The strengthened statement demands that the time and the complete array length fit. It also checks that the length instruction returns the true length and every valid address has a word representation at which the input instruction returns the original cell value.

[The in-memory proof](FitsMemory.lean) uses the same numerical margin. It checks the initial registers holding n, t and u and proves a readback property for the entire input and certificate. The two proofs require positive certificate and time constants. The deadline uses 5K + 1 in place of the original 5K, which makes positivity immediate. All other logic of the final speedup proofs is retained. In both cases discarding the stronger guarantees gives the original statement.

[The library bridge](FitsBridge.lean) and [the in-memory bridge](FitsMemoryBridge.lean) compare the exact statements with the predicates used to calculate the minimum widths. Their function is to ensure that the witness conditions being optimized really are the ones under review.

The stricter array margin in the in-memory repair is more than that model needs. Its memory holds only the input and the certificate, and its scalar arguments are in registers. The lower bound on width uses only t, so requiring just enough space for those two strings gives exactly the same minimum for this example.

## Replay

Use Lean 4.34.1 and the pinned upstream source at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. In the upstream Lake project, first build `RamLinearTime.Speedup` and `RamLinearTime.InMemory.Speedup`. Run `lake env sh /path/to/this/folder/replay.sh /path/to/crypto-notes` from that project. Alternatively set `LEAN_PATH` to the already built upstream libraries before running the script. The runner regenerates the adapted sources from the pinned Git objects, compares them byte for byte with the checked-in copies, and builds all six audit modules in a temporary directory.
