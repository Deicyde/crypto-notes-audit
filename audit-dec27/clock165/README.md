# Note 165 · Two deadlines that force a wider verifier

The [earlier clock argument](../../verifier-width/Clocks.md) used a source program that waits before accepting. **Lean now checks that, on one 16-word input, every verifier that answers correctly at 128 and 256 steps must have a word multiplier of at least two.** This holds independently in both original interfaces of [Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L64). It includes the possibility of zero certificate and time constants in the Lean statements.

## Why both deadlines matter

The source clocks ignore the data and count down from 64. The input is a list of 16 zeros, so it satisfies the [input restrictions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L25-L43). Both deadlines are powers of two between 16 and 16², as required by the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L34).

| Observation | 128 steps | 256 steps |
|---|---:|---:|
| Source accepts in time | No | Yes |
| Iterated logarithm | 4 | 4 |
| Certificate words for constant C | 32C | 64C |
| Deadline read at five bits | 0 | 0 |
| Library input length read at five bits | 19 | 19 |

[Clock165.lean](Clock165.lean) proves the library clock first accepts at step 199. The in-memory clock first stands at the accept instruction at step 197. Charging for that instruction would give 198. The conclusions about the two deadlines are identical.

At multiplier one a verifier has five-bit words and 32 addresses. Take the long certificate that passes every test at 256 and truncate it to 32C words. For C ≥ 1 every visible certificate cell is retained. For C = 0 both certificates are empty. In the library the arrays differ in length by a multiple of 32. In memory the verifier gets the same initial registers and cells. Each individual test therefore runs identically at the two deadlines.

The earlier test has at most as much time as the later one. This is where the **requirement to halt on every certificate** matters. It must already have returned a verdict at the earlier cutoff. A rejection there cannot become an acceptance later. The same truncated certificate consequently passes every test at 128, contradicting the earlier source verdict.

The two `need_width` lemmas apply to any source with that change in verdict. The two `threshold` lemmas verify the actual clocks. The `clock_lower_bound` lemmas require correctness only on powers of two. The `from_speedup` lemmas take the original `Speedup` and `InMemorySpeedup` propositions as hypotheses, checking that the proof uses exactly their obligations. Lean calls the multiplier `factor + 1`, so the result is expressed as `1 ≤ V.factor`.

## The exact minimum for a fixed library program

The [general clock argument](../ripple165/README.md) now has a Lean proof against the original machine modules. Fix one source program before choosing the polynomial exponent d. With the library machine, the least verifier multiplier for this program is **exactly d for every d ≥ 2**. Restricting the deadlines to powers of two gives the same minimum. With the in-memory machine, a second fixed program gives the same lower bound.

* [Window.lean](Window.lean) picks an input length n and two powers t and 2t in the interval from n to nᵈ. The same pair works for every smaller positive multiplier c, every certificate constant and every time constant. Both deadlines have the same iterated logarithm. For a verifier with W addresses, t and the early certificate length are divisible by W, and the late certificate length is exactly twice the early one.
* [Collision.lean](Collision.lean) verifies the truncation and early-verdict implication in both models. No size or positivity assumption on either constant is needed. [Delay.lean](Delay.lean) separately checks that a source chosen **after** a deadline can distinguish it from twice that deadline.
* [AllWidths.lean](AllWidths.lean) uses the [fixed library counter](../ripple165/Counter.lean) and [fixed in-memory counter](../ripple165/MemoryCounter.lean). With t = 2ᵃ the first input word is a − 3 and the rest are zero. Each counter misses t and accepts by 2t. Thus every proposed verifier of smaller width gives a contradiction even under the restricted schedule.
* The matching [library checker](../ripple165/Compare.lean) has the same instructions for all d. Only the word multiplier changes. The final theorem `exact_minimum` checks its full verdict and certificate obligations for **all** admissible inputs and deadlines with C = 1 and K = 13.

The upper bound uses the library machine’s separate, initially blank working memory. The in-memory proof of the counter’s exact time uses a zero tail on the chosen input. It gives no matching checker on arbitrary input tails. Neither proof claims a lower bound of d for every source.

## Impact on finding 16

[The model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L23-L25) requires the extra arguments to fit. The Lean interfaces omit that separate promise. For some source programs [the omission changes the minimum width](../../note-165/fits/README.md). For these clocks the answers themselves rule out the smallest width. See also the [single fixed program for all exponents](../ripple165/README.md).

[The library construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Speedup.lean#L72-L113) and [in-memory construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/Speedup.lean#L137-L210) allow the width to depend on the polynomial exponent. [Theorem 1.1’s separation proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L86-L115) chooses a verifier after fixing that exponent. This test supplies no contradiction to either theorem.

## Reproduction

Use Lean 4.34.1. From the pinned upstream checkout, with AUDIT set to the absolute path of this audit checkout, run the following commands.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build RamLinearTime.Statements RamLinearTime.Background.Growth RamLinearTime.Background.Polynomial Shared.Complexity.WordRAM.Basic
lake env sh "$AUDIT/audit-dec27/clock165/replay.sh" "$SOURCE"
lake env sh "$AUDIT/audit-dec27/clock165/all.sh" "$SOURCE"
```

The [runner](replay.sh) also works with LEAN_PATH set to these prebuilt upstream libraries. This check used the native modules and [nine axiom reports](expected.log). It checks an implication from the original speedup propositions and the two unconditional clock bounds. It does not rebuild the full speedup or separation proofs. The earlier [independent interpreter](../../verifier-width/deadlines.py) was rerun and matched [its log](../../verifier-width/deadlines.log), including the 197, 198 and 199 thresholds.

The [second runner](all.sh) compiles eight audit modules against the native upstream definitions, including the three counter and checker files from the neighboring directory. It compares [42 axiom reports](all.log) from those compilations, including the original nine. No definition extracts are used in this run.
