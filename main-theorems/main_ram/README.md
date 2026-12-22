# Note 165, Theorem 1.3 — verifier argument size

The formal statement `InMemorySpeedup` allows a verifier whose time argument overflows its register. The paper requires sufficient width for every auxiliary argument. This is a gap in the specification of a witness. It does not disprove the speedup theorem or undermine the time separation. The proof constructs a wider machine.

## Reproduce

The source revision is `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Use the Lean version in note 165's toolchain file, v4.34.1. From this folder, run

```sh
bash replay.sh /path/to/crypto-notes
```

The script regenerates `VerifierCheck.lean` from that checkout and the four local fragments. It runs Lean with automatic implicit declarations disabled. Alternatively, check the generated standalone file with `lean +leanprover/lean4:v4.34.1 -DautoImplicit=false VerifierCheck.lean`. The file `result.log` records the axiom reports. They contain only `propext` and `Quot.sound`.

This is a standalone extraction, not a full project build. Relative to the note's `lean/RamLinearTime` directory, the script takes `Definitions.lean` lines 25–31, `Definitions/InMemory.lean` lines 10–97, and `Statements.lean` lines 61–64 verbatim. The supporting fragments give standard definitions for iteration and function update, use a predicate for the set of strings, and use Lean's natural numbers. Proving the verifier property for **every** natural certificate length avoids the need for real logarithms and rounding.

## Witness and impact

Both machines have one instruction, reject, and factor zero. They are deterministic. Take d = 2 and C = K = 1. For every input, time bound and certificate length, every test rejects, and the original machine never accepts. Thus both sides of the acceptance equivalence are false. The Lean proofs `admissible` and `bad_witness` check this for every length function, including the paper's specified function.

At n = 4 and t = 16, t is a power of two and n ≤ t ≤ n². The word length is 3. The verifier starts with 0 in register 1 because t is reduced modulo 8. The proofs `parameters` and `time_truncated` check these facts. Independently, log* 16 = 3, so m = 6 would require 10 cells for x and y in an 8-cell memory. The check does not rely on this latter calculation.

The paper requires C ≥ 1 in `tex/intro.tex:28` and arguments that fit in `tex/model.tex:23`. The Lean statement in `Statements.lean:57–64` could state `1 ≤ C`, `t < 2 ^ w`, and `x.length + m ≤ 2 ^ w`. The proof in `InMemory/Speedup.lean:189–210` selects `V.C + 1` and derives bounds named `short`, `word`, and `room` that already ensure those requirements. Its auxiliary `Verifier.exists_power` is in `Speedup.lean:71–85`. The displayed assertion currently omits those guarantees. A consumer who obtains an arbitrary existential witness cannot assume its arguments fit.

## Width arithmetic

`WidthBounds.lean` independently checks two consequences of the inequalities in the source proofs. It takes those inequalities as hypotheses. It also proves that for every j ≥ 1, a time of (2ʲ)² reads as zero in a (j + 1)-bit word. Run it with `lean +leanprover/lean4:v4.34.1 -DautoImplicit=false WidthBounds.lean`.

The library machine cannot print an answer in zero steps, as noted in upstream `RamLinearTime/Sanity.lean:148–152`. Hence its obligations force positive C when d ≥ 1. The in-memory rejector can already be at a reject instruction in zero steps. Its witness works even with C = 0. Both truncation examples use C = 1.
