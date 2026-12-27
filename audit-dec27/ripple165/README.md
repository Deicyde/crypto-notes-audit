# Note 165 · One source program forces growing verifier widths

**The same 13-instruction program forces a verifier multiplier of at least d for every exponent d ≥ 2.** The source always uses the smallest word size. For the library version of [Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L44), multiplier d also suffices. The verifier code can be fixed once. Only its word width needs to change.

This sharpens the [earlier clock test](../../verifier-width/Clocks.md), where the source depended on d. It explains why the quantifier order in the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L34) matters. Choosing the verifier **after** d, as the theorem does, is essential. No single fixed verifier width works for this source across all exponents. This is a control for [finding 16](../../note-165/fits/README.md) and leaves Theorem 1.3 intact.

## A program with an exact running time

The first input word k is smaller than the input length n. Use k initially clear memory cells as a binary counter and increment until a carry reaches position k. Each changed bit costs seven steps. After all lower i bits have cycled, the program has restored their original zeros and has left every other cell untouched. The count of bit changes is 2(2ᵏ − 1). Including setup and output, the first acceptance time is

$$
T(k) = 6 + 14(2^k - 1) = 14 \cdot 2^k - 8.
$$

[Counter.lean](Counter.lean) checks every instruction against the [original shared machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L30-L94). For the [in-memory version](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L31-L97), use input k followed by zeros. [MemoryCounter.lean](MemoryCounter.lean) reads and clears the first cell before the loop. Its 14 instructions include a final accept position that costs no step. The first acceptance time is the same. In either case, if t = 2ᵃ with 4 ≤ a < n, choosing k = a − 3 makes T(k) strictly greater than t and at most 2t.

## Why every smaller width fails

The following argument connects the programs to the theorem for arbitrary d. It uses only powers of two as deadlines. The numeric [16-word check](../clock165/README.md) verifies the same reasoning for different clocks directly against the original verifier statements.

Let λ = floor(log₂ n) + 1. A verifier with multiplier c has cλ bits and W = 2^(cλ) addresses. We need a single n and a pair t, 2t that work for all 1 ≤ c < d and every choice of certificate constant C.

1. Let h = 16d, L = 2ʰ and A = tower(L − 1), where tower(0) = 1 and tower(i + 1) = 2^tower(i). Set j = floor(A/d) + 1, n = 2ʲ, a = A − 1 and t = 2ᵃ.
2. The [elementary square bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/Growth.lean#L8-L15) gives A ≥ 2ʰ ≥ (h + 4d + 2)d. Thus j ≥ h + 4d + 3. From (j − 1)d ≤ A < jd we get j ≤ a and a < jd ≤ j²/4 < 2ʲ. Consequently 4 ≤ a < n and n ≤ t < 2t ≤ nᵈ.
3. Both deadlines lie in (A, 2ᴬ], so their [iterated logarithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/LogStar.lean#L10-L46) is L. Moreover a − h − (d − 1)(j + 1) ≥ j − 2d − h ≥ 0. Since λ = j + 1, t is divisible by WL.
4. The [certificate lengths](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Background/Growth.lean#L24-L42) are therefore exactly m = Ct/L and 2m. Both are multiples of W. Truncating a passing late certificate to m words preserves all accessible cells, the wrapped deadline and the library's wrapped array length. This includes C = 0. For each test name, the earlier computation must halt with a verdict. Since the identical later computation accepts, it must accept earlier too.

The input with k = a − 3 violates that conclusion. This proves the lower bound for both conventions. The argument allows C and the time constant to depend arbitrarily on d.

## Why multiplier d suffices in the library

A verifier can check the exact deadline with 13 instructions. It reads t and k and computes

$$
q = \lfloor t/14 \rfloor + [t \bmod 14 > 5].
$$

It accepts when shifting q right by k leaves a positive number. This is equivalent to t ≥ T(k). The formula avoids overflowing a word while computing t + 8. For example, at n = 3, d = 2 and t = 9, a four-bit word would wrap 17 to 1. For k = 0 the correct result is acceptance.

[Compare.lean](Compare.lean) verifies that program, including its behavior on every suffix after k. It also proves nᵈ + n + 3 < 2^(dλ). With C = 1 the certificate length m is between 1 and t, so the entire array and the test name fit. Taking K = 13 gives enough time under the formal K·m budget. If the source accepts, the all-zero certificate works for every test. If it rejects, test zero fails on every certificate. This also handles the non-power-of-two deadlines in Lean.

## Scope and reproduction

Lean checks the source execution, the two contrasting verdicts, the library verifier computation and the space for the entire array. The [native extension](../clock165/README.md#the-exact-minimum-for-a-fixed-library-program) also checks the general choice of deadlines, both lower bounds and the matching library upper bound with the original verifier quantifiers. This check supplies no matching in-memory upper bound and makes no claim about optimal instruction counts. The [separation in Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L86-L115) only needs a verifier at its chosen exponent.

Run from this directory with Lean 4.34.1 and Python 3.10 or later.

```sh
sh replay.sh /absolute/path/to/crypto-notes
python3 -B finite.py > actual.log
diff -u finite.log actual.log
```

The [runner](replay.sh) rebuilds the original shared word machine from the pinned checkout. It separately regenerates the [in-memory definitions](MemorySource.lean), replacing the Mathlib prelude with Std, natural-number notation and pointwise function update. It checks byte equality and [22 axiom reports](expected.log). The [finite check](finite.py) independently counts changed bits and makes 51,317 admissible comparisons at endpoints and near thresholds. [Three of those tests](finite.log) would overflow on direct addition.
