# Note 15 · What the processor tests counted

Review of [Anthropic’s processor model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/README.md) at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`. [Reproduce this review](README.md) or inspect the [check outputs](logs/).

**Two Arm hardware summaries label 192 trials as shared faults even though the model skipped every one.** A separate x86 control test left 110 of its 1,907 inputs unchanged. Both discrepancies can be traced from the original source to published counts.

These findings affect the evidence for test coverage. The [Arm instruction theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/sail/SailArm/Step.lean#L37-L45) assumes a successful model step and further conditions. The skipped trials do not refute it. I found no evidence here of an incorrect processor result or a failure of the mathematical proofs.

## 1. The shared-fault counter only reads the processor’s outcome

The [Arm comparison loop](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/Isa/A64/DiffTest.lean#L65-L81) increments a counter when the processor record reports a fault. If parsing failed, it skips the model and returns an empty list of differences. The [shell formatter](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/run.sh#L23-L28) labels that counter “faults in both”. A shared fault would require a fault on each side.

| Any-length suite | Forms run | Trials | Labeled as shared faults | Model executions for those faults |
|---|---:|---:|---:|---:|
| [Neoverse V1, 256 bits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/results/processors.txt#L148-L152) | 24 | 2,304 | 96 | 0 |
| [Neoverse V2, 128 bits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/results/processors.txt#L156-L163) | 32 | 3,072 | 96 | 0 |
| [QEMU, 256 bits](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/results/emulators.txt#L16-L20) | 32 | 3,072 | 96 | 0 |

The first two rows account for 192 hardware trials. QEMU contributes 96 separate emulator trials. All three rows identify one load, `ldr`, with no state compared.

1. The [runner](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/run.sh#L8-L17) combines 19 entries from the main list with [13 additional entries](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/a64/any.txt#L1-L13). The sole load is `ldr x1, [x2, #0xfffffff8]`.
2. Each form gets [up to 96 trials](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/run.sh#L41-L44). Each row contains exactly 96 times the number of forms run. The [generator](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/a64/run.c#L88-L95) stops early for an absent instruction. The comparator emits `ONLY FAULTS` when the processor faulted on every trial of a form. The runner displays this as “no state compared”. The one load therefore accounts for all 96 faults in each row.
3. The [address parser](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/Isa/A64/Parse.lean#L155-L161) invokes an [offset check](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/Isa/A64/Parse.lean#L96-L98) that rejects this literal. [The Lean check](ParseCheck.lean) runs the parser and proves the offset rejection in the kernel [without axioms](logs/kernel.log). This rejection is intentional.

The [replay](logs/replay.log) also supplies synthetic processor faults for an ordinary addition. The comparator duly flags a difference and fails. The formatter still calls all 96 faults shared. This control isolates the labeling error. The published rows themselves disclose the skipped load.

**Correction.** Label the current count “processor faults”. Give unmodeled records their own count. Count a shared fault only after evaluating both outcomes.

## 2. Only 1,721 of 1,907 x86 controls were changed and modeled

The [test description](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/README.md#L9-L17) says each form is changed for the control. The [generator](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/x86/mutate.py#L10-L20) returns the original text when it finds no alternative. [The runner](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/run.sh#L29-L33) drops identical pairs from the missed-change list and treats parser rejections as seen.

| Outcome for the [Ice Lake control](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/results/processors.txt#L34-L59) | Forms |
|---|---:|
| Generator returned the original instruction | 110 |
| Changed instruction rejected by the model | 76 |
| Changed, modeled and reported different | 1,696 |
| Changed, modeled and listed as unseen | 25 |
| Total | 1,907 |

For example, [line 32](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/x86/used.txt#L32) keeps `addl %ebx, %esi` unchanged. On [line 8](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/x86/used.txt#L8), the generator changes an addition to a shift that the parser rejects. I ran the [original generator](logs/form_counts.log) and [original Lean parser](logs/control_parser.log). The two excluded groups are disjoint. In all, 1,797 inputs changed and 1,721 changed inputs had a model. This concerns the control list, which is separate from the 360 seeded tests below.

**Correction.** Report attempted changes, unchanged inputs, rejected inputs and compared changes separately. State which group supplies the denominator.

## 3. A stored PASS includes a failed comparison

The [byte record](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/results/bytes.txt#L57-L63) reports nine differences across four x86 encodings in the s2n-bignum sweep and ends in `PASS`. The [authors disclose the failed run](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/bytes/README.md#L7-L9) and attribute it to their comparison driver returning no result for those cases. The [live comparator](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/bytes/cases.py#L53-L62) exits unsuccessfully on any counted difference. [The runner](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/bytes/run.sh#L29-L32) carries that failure through [the sweep and final exit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/bytes/run.sh#L45-L62).

The [stored-record check](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/tools/check/record.py#L197-L212) verifies the recorded verdict and file digest. [It accepts this record](logs/bytes_check.log), as expected from its [documented purpose](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/tools/check/README.md#L51-L53). The overall verdict alone cannot establish that every subrun passed. The available evidence does not explain how that verdict was selected.

**Correction.** Distinguish a clean pass from an accepted exception. Keep a per-run status alongside the explanation.

## 4. The hardware byte sweep misses two supported x86 encodings

The [sweep description](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/bytes/README.md#L5) says it tries all legacy prefixes. The [generator](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/tools/Bytes.lean#L64-L88) explicitly starts with no legacy prefix, `66`, `F2` or `F3`. The [decoder](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/Isa/X86/Decode.lean#L24-L33) also recognizes two long no-operation instructions containing the segment prefix `2E`.

| Encoding | Nearest listed case of equal length |
|---|---:|
| `66 2e 0f 1f 84 00 00 00 00 00` | 16 bits away |
| `66 66 2e 0f 1f 84 00 00 00 00 00` | 26 bits away |

A missing prefix in the list alone would not establish the gap. The generated suffix might complete the bytes by chance. The [finite check](prefix_coverage.py) enumerates 69,632 possible legacy beginnings and shows that for every matching beginning, the next two required bytes are incompatible with the generator. Neither encoding appears in the listed byte cases or is reachable through a one-bit control. The [separate decoder-only list](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/x86/encodings.txt#L2156-L2198) contains both. [Check output](logs/prefix_coverage.log).

**Correction.** Name the prefix subset and include both supported long no-ops explicitly in the hardware byte cases.

## 5. Counts of trials and distinct edits answer different questions

The published totals reconcile as counts of test entries. Repeated work can be useful when it targets a different proof or exercises a different processor state.

| Suite | Published entries | What the recount found |
|---|---:|---|
| [Seeded mutations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/README.md#L84) | 360 reported seen | 358 distinct edited file contents including the file path, or 359 when counting the suite too |
| [Sail mutations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/sail/README.md#L68-L70) | 380 attempts, 364 refusals, 16 limits | 371 distinct edit instructions, or 379 when counting the proof target too |
| [Arm forms on V2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/README.md#L75-L78) | 4,834 regular and 828 vector entries | 5,662 entries, 5,369 distinct text and mode pairs, 4,826 distinct assembly strings |

For the first suite I reconstructed the files using [the runner’s replacement rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/seeded.py#L39-L45). Seed rows [83](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/seeds.txt#L83) and [115](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/seeds.txt#L115) generate identical files for the same Arm suite. Rows [215](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/seeds.txt#L215) and [243](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/seeds.txt#L243) generate an identical change for different architectures. The test log accounts for every seed.

For Sail, I grouped the [edit instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/sail/mutants.py#L43-L48) by source module, original fragment and replacement. Eight edits have different proof targets. Rows [66](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/sail/mutants-x86.txt#L66) and [174](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/sail/mutants-x86.txt#L174) repeat even the target. The 16 resource limits remain distinct from proof refusals.

For Arm, a form is defined as a line of assembly. Reusing that line can exercise different data or vector lengths. The [list recount](logs/form_counts.log) and [mutation recount](logs/count_mutations.log) describe coverage, without claiming a missed failure.

## 6. Additional counter behavior

- **Decoder summaries.** The [x86](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/results/processors.txt#L23-L27) and [Arm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/results/processors.txt#L122-L128) all-list rows leave 100 and 5 inputs respectively outside both the unread and compared counts. The [comparison tool](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/tools/Agree.lean#L40-L52) can decode the bytes and then skip a line if it cannot parse the text. The [runner](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/run.sh#L47-L52) omits those messages from its report. In a [four-input demonstration](logs/decoder_counts.log), the tool decodes all four byte sequences, accepts one text and skips three. The published 27,154 comparisons add up correctly. The aggregate logs do not identify every skipped line.
- **Two synthetic examples.** The [byte counter](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/bytes/cases.py#L41-L62) labels a next address equal to its own starting address as beyond the address space. With one successful and one unavailable trial for the same encoding it reports zero run and one compared. The [examples](logs/bytes_check.log) show possible outputs. I cannot attribute either to a specific historical trial.
- **Stricter model behavior.** The [28 baseline rows](logs/processor-counts.csv) from 12 processors contain 16,044 records in the model-only category, including 308 from the suite of forms used by other notes. The [documentation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/test/README.md#L17) explicitly allows stricter behavior. Some records may involve the test-buffer boundary. These totals count repeated trials across machines and are separate from the misclassified shared faults.

## Scope of verification

I compiled the 42 Lean modules needed by the comparison tools, ran the original parsers, reconstructed test inputs and checked the published summaries. The [source records](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/results/processors.txt#L1-L10) say the hardware runs predate minor shell changes. Counts tied to these runs assume the documented lists and setup. I did not obtain the raw hardware traces, rerun the processors, emulator or full mutation suite, or rebuild the Sail proofs. The initial full Lake build hit a thread limit in another module. The isolated build uses the original Lean sources and avoids that dependency.
