# Do findings 56 and 58 change the main theorems?

**Both main results survive.** The difference in finding 56 never reaches the main proof. The difference in finding 58 occurs in the first round for both colors, but the proof still gives the stated bound. This follow-up extends the [previous analysis](https://github.com/Deicyde/crypto-notes-audit/tree/19ff4a5cbb110f0975c19351330815c4dcce83a1/proof-followups) of [upstream revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). It adds evidence to two existing findings.

## Finding 56

The paper lets the degree cutoff reach the size of the field. Lean's lemma requires a field at least twice as large as the cutoff. Every call in the main proof has **at least 64 times the required size**, including the route for small fields.

The [smaller-grid argument](Rank.md#recovering-the-whole-printed-range) also recovers both claims of the paper's wider lemma. We can count solutions below a smaller cutoff, where evaluation works, because those solutions also count toward the original lower bounds. In the four-element example, [64 of the 16,384 solutions](Rank.md#replay-of-the-four-element-example) already suffice. Lean checked the arithmetic. The passage from smaller solution spaces to the full statement is a written mathematical argument.

## Finding 58

A vertex whose color is fixed sends the same message whatever it hears. Lean uses that fact directly. The paper's formula multiplies the recorded incoming weights. With an empty starting table, it allows zero at the next step. For **both colors**, Lean records **8,186,470,865 / 2³⁵** in paper units at the most favorable message at the respective test points. The [actual first-round checks](Transport58.md#exact-first-round-check) show this disagreement using the saved states.

The printed lemma allows the missing weight to start on the worst message. [Building replacement tables](Transport58.md#a-replacement-certificate-for-the-printed-lemma) preserves the needed lower bounds through all 240 rounds. The [final calculation](Endpoints.md) gives at most **0.12019762939453125 N** edges cut by the proof's conservative route, below **0.1202 N** for the stated graph sizes. The two same-color estimates alone also suffice, even if each is weakened by another 0.000006.

## What was verified

- [Lean numerical replay](numerical.log) rebuilt the 20 upstream modules needed for the arithmetic. The kernel checked 52 single rounds, 10 shared endpoints and 9 mixed cases for each color, 142 checks altogether. The [schedule check](Replay.lean) covers 52 + 186 = 238 rounds. The proof uses monotonicity for the remaining two. The state generator saves its last candidate at iteration 216. The proof certifies that candidate by round 238.
- [Exact.lean](Exact.lean) checks equality for all four rounded integer outputs before the final factor κ². [The paper replay](paper.log) separately matches the authors' expected output, including the stars and pairs checks. A successful run verifies reproducibility of the numerical outputs.
- The [interpolation check](Blend.lean) and [pair calculation](EndpointBudget.lean) prove arithmetic statements after clearing denominators. The arguments for real probabilities, the comparison of the two sequences, and the connections to the graph and rank theorems are written proofs. This review did not rebuild the upstream Mathlib proofs or change either upstream statement.

## Reproduction

Use a trusted checkout of the [pinned source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9), Lean 4.34.1 through elan, Python 3.11 or newer and Bash. The paper replay also needs a C compiler with `unsigned __int128` support. Run these commands from this directory.

```sh
source_dir=/path/to/crypto-notes
bash check.sh "$source_dir"
bash run-paper.sh "$source_dir"
bash run-numerical.sh "$source_dir"
```

[check.sh](check.sh) verifies the [checksums](SHA256SUMS.txt), compares the standalone Lean and Python results to the logs, checks source constants, and rebuilds the short red prefix. [run-paper.sh](run-paper.sh) runs the paper's C and Python computation in a temporary directory and compares it to the upstream output. Set `CC` to select the compiler.

[run-numerical.sh](run-numerical.sh) runs the longer numerical replay from scratch, including [the blue check](Mirror.lean). Allow tens of minutes, several gigabytes of memory and at least 1 GiB of temporary disk space. Compare the output with [numerical.log](numerical.log). The first line includes platform-specific version information. All three scripts leave the source checkout unchanged.
