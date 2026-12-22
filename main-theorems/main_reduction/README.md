# Note 187 • What the reduction statement guarantees

Use Lean 4.34.1 and the source checkout at a9d52cd52f439085d5bcb306a8c318cd258878e9. From this folder, run

```sh
bash replay.sh /path/to/crypto-notes
python3 check_lengths.py
```

The report gives the concrete 3SUM example. The Python script checks an exact finite probability, the exponent arithmetic and the lengths for five parameter choices. The Lean file checks the logical form after the probability conditions have been simplified. It also checks the deterministic parts of the more general argument below. The file imports the actual shared `Circuit` and `WordRAM` definitions. It does not import the full `Reduces` predicate, calculate the probability of success in Lean, or formalize the enumeration and simulation of algorithms.

## Why having both cost models still leaves a question of uniformity

This is a separate example with two artificial, decidable tasks. Its purpose is to distinguish the generic definition from the stronger claim about constructing a procedure. It says nothing about the difficulty of solving 3SUM.

Use one ignored input bit in each task. R requires one prescribed n-bit output and Q requires one prescribed bit. Use worst-case probability of the correct answer. Set ι = 1, ϑ = τ = 2 and x = 0. Thus the hypothesis for a given size requires success probability 1. Both tasks have short outputs with the standard bit encodings.

1. **Choose the answers to R.** At even n the correct string is all zeros. At odd n enumerate the first n word machines, including their word-length factors, from a fixed effective list indexed from zero. Run each on the zero input bit with the prescribed size header and all-zero randomness for n² steps. Let bit i of the answer be the complement of bit i of machine i’s output. Use a default bit for a timeout or a malformed output. Calculating this string takes finite time. Call it L(n).
2. **Choose the answers to Q.** At even n the answer is zero. At odd n ≥ 3 let i be the number of factors of two in ⌊n/2⌋. Simulate randomized Turing program i on the unary size and L(n), for at most 2ⁿ steps on each random tape of that length, padding unused coins. Count a timeout or invalid result as zero. Take the opposite of its majority answer, breaking ties in the majority calculation in favor of zero. This too is computable. The answer at n = 1 is immaterial. Each program index occurs at arbitrarily large odd lengths, for example n = 2·2ⁱ·(2r+1)+1 as r grows.
3. **For time, the implication holds.** A fixed word machine i that respects its budget eventually cannot be perfect at odd n > i. It fails on at least the all-zero random tape, which has positive probability in the finite experiment. At even n, Q always accepts the zero answer. Thus for each eligible machine, the program that prints zero suffices for the eventual implication. On the infinitely many even lengths a simple program that prints n zeros solves R perfectly in linear time.
4. **For size, the implication holds.** The circuit at each n can hardwire Q’s correct bit without any gates. Its input and output take two bits. These fit the budget for n ≥ 2. No algorithm for generating the circuits is required.
5. **One efficiently sampled procedure would contradict the choice of Q.** At each n there is a perfect oracle for R of size at most n² for large n. It returns L(n) on either input, using constant wires. Given L(n) as auxiliary input, a single polynomial-time procedure with this oracle can be simulated in randomized polynomial time, including sampling and evaluating its circuit. Use only efficiently computable size parameters and fixed constants. Even a sampler within total variation distance 1/12 of an exact procedure with success 2/3 retains success greater than 1/2. Its simulator has some fixed index i. For arbitrarily large n scheduled for i, the 2ⁿ simulation budget suffices, and Q is defined to have the opposite answer from that simulator’s majority. This contradicts the required success.

The two implications therefore do not by themselves supply the common, efficiently samplable reduction. The extra information in the paper’s construction matters. For the concrete problems, one could still prove the stronger statement by specifying the procedure and analyzing its uniformity.

## What the Lean file covers

- `cutoff_after_spike` and `no_common_cutoff_for_these_answers` check the order of the quantifiers for the particular bad answers in the report. The latter assumes an unbounded family of lengths. Other answers can meet stronger guarantees.
- `perfect_only_even` and `time_transfer` give the diagonal contradiction for arbitrary tables of output bits. `zero_output` checks the one-instruction word program.
- `constant_circuit` and `size_transfer` verify the zero-gate circuit and its input/output budget.
- `no_single_predictor` checks that the target disagrees with each row of any table of majority predictions at arbitrarily large odd lengths. The identification of rows with bounded simulations is the mathematical argument above.

The model in note 187 uses finite randomness for each run. In the time case a complete tape of n² words suffices. A single bad tape therefore excludes probability one. The proof uses no assertion that all possible infinite random streams have positive measure.
