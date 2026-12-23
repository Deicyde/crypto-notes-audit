# Note 174 · What changes when proof search is measured in bits?

**A single 93-bit clause forces at least $2^{258}$ output literals if we feed binary variable numbers directly into the original construction.** Renaming the same three variables to 0, 1 and 2 first gives a 27-bit input to the original machine. Lean verifies that this repair works on every input, including unsatisfiable formulas.

There is a separate issue on the output side. Substituting the bit length of the unary formula into the last inequality of the proof makes it fail at the published exponent $1/100$. If we measure just the formula in bits, writing the output names in binary recovers $1/100$. Charging for the accompanying proof budget changes the calculation again.

**Theorem 11.7 survives both checks.** The paper and Lean measure formula length in literal occurrences. Lean charges running time to the encoded input, including the unary names. The tests below change those conventions explicitly. We also recover the original Lean statements `DenseCNF.ProofSearch` and `DenseCNF.HardToApproximate`.

## Input names and running time

Write $L$ for the number of input literal occurrences and $m$ for the number of clauses. The upstream reduction chooses a depth $n$ by adding a fixed padding constant $n_0$, $L$, $m$, every numerical variable name at every occurrence, and 1. A large number can therefore make the tree very deep.

Consider variables $0,1,2^r$ for $r\ge 1$. One all-positive clause is satisfiable. Taking all eight patterns of signs makes the formula unsatisfiable. In both families the binary input has at most $32r+241$ bits. The unchanged construction writes at least $2^{8r+10}$ literal occurrences, whatever the padding constant. The table shows what happens at $r=31$.

| Input | Literals | Binary input bits | Unary bits after renaming | Output literals without renaming |
|---|---:|---:|---:|---:|
| One positive clause | 3 | 93 | 27 | $\ge 2^{258}$ |
| All eight sign patterns | 24 | 713 | 185 | $\ge 2^{258}$ |

[Unpacked.lean](Unpacked.lean) derives the lower bound from the original formula and table definitions without materializing the output. On either family alone, no polynomial-time machine can match the original output literal count for all $r$, however it encodes the output names. This closes the size assumption in the [earlier audit](../note-174/README.md). Its separate obstruction to a running-time budget based solely on $L$ still applies.

### A normalization with an exact worst case

[Names.lean](Names.lean) numbers variables consecutively in order of their last appearances. Injectively relabeling the input gives exactly the same normalized formula. The procedure works for any coded name type with decidable equality. The first step preserves clause order, widths and signs. A second step moves any empty clause to the front and keeps only one copy, since empty clauses contribute nothing to $L$. Both steps preserve satisfiability, literal count and every upper bound on clause width.

| Stage | Proven upper bound |
|---|---|
| Read and normalize the input | Polynomial time in the original tape length |
| Unary tape after renaming alone | $L^2+5L+2m+1$ bits |
| Unary tape after also consolidating empty clauses | $L^2+7L+3$ bits |
| Run the original machine on that tape | $(L^2+7L+4)^e$ steps and output bits for one fixed $e$ |

For every $L$, one empty clause and $L$ positive unit clauses on distinct variables attain the third bound. Every injective choice of unary labels on that formula costs at least as much. This optimality claim is limited to renaming with the clause structure fixed.

[Repaired.lean](Repaired.lean) supplies one second-stage machine and exponent for all input name types. After normalization the original depth has exact maximum $n_0+(L^2+3L+4)/2$. A separate variant uses $n_0+L+1$ because each label is below $L$ and at most $L+1$ clauses remain. It retains the original proof guarantees. On disjoint positive triples with $L\ge 8k+n_0+1$ and integer $k\ge 1$, the old depth produces at least $k^8$ times as many output literals as the new one. This compares output sizes only.

## Output length and proof length

The original theorem gives a polynomial-time map from each formula of width at most three to an unsatisfiable formula $\Phi$ with $N\ge L$ literal occurrences. A satisfiable input gives an ordinary resolution refutation with at most $112N$ lines. For an unsatisfiable input, every parity-resolution refutation needs at least $2^{N^{1/100}}$ lines.

For the new tests, $B$ counts the encoded bits of $\Phi$, $T=42B^2$ is a proof budget, and $P$ counts the bits of the pair $(\Phi,T)$. Proof bits count the encoded list of parity clauses, with no extra premise pointers. The two choices of exponent base below are $X=B$ for the formula alone and $X=P$ for the full pair.

For every language in NP and each fixed positive $c$ **strictly below** the relevant entry, a polynomial-time reduction produces an unsatisfiable formula with a parity-resolution refutation. Even on the shortest inputs, $B$ is at least the source string length.

* **Yes case.** Some ordinary resolution refutation has at most $112N$ lines. Some parity-resolution refutation takes at most $T$ bits. These can be different proofs.
* **No case.** Every parity-resolution refutation takes more than $T\,2^{X^c}$ lines and more than that many bits.

| Table and output variable names | Formula alone, $B$ | Pair with binary $T$, $P$ | Pair with unary $T$, $P$ |
|---|---:|---:|---:|
| Cubic, unary names | 1/130 | 1/130 | 1/260 |
| Cubic, binary names | 1/80 | 1/80 | 1/160 |
| Larger fixed degree allowed, unary names | 1/30 | 1/30 | 1/60 |
| Larger fixed degree allowed, binary names | 1/20 | 1/20 | 1/40 |

The degree and padding may depend on the exponent. They are fixed before the input arrives.

### Why the original comparison changes

The paper takes a power-of-two table size $8n^3\le s<16n^3$. Upstream Lean uses $4n^3\le s\le 8n^3$ and fills unused slots with a tautology. Our cubic checks use the actual Lean construction. Here $s$ counts addresses per level, distinct from the proof budget $T$.

Fix one choice of copies and signs in the pointer clauses. Each triple of level, source address and string position identifies a distinct variable, giving $n^2s$ names. Each occurs once for every destination address in the selected clauses. Any $q$ distinct unary natural numbers cost at least $1+3+\cdots+(2q-1)=q^2$ bits in total. Those occurrences alone give

$$
B\ge s(n^2s)^2=n^4s^3\ge64n^{13}.
$$

The base-two logarithm of the intermediate lower bound used by Lean is at most $n^{1/10}/5$, whereas $B^{1/100}\ge n^{13/100}$. Consequently the intermediate bound falls short for every input and every fixed padding constant. **This gives no upper bound on the actual shortest refutation.**

[BitGap.lean](BitGap.lean) proves the comparison in both directions for table degree $d\ge3$. The limits for unary and binary names are respectively $(d-2)/(10(4+3d))$ and $(d-2)/(10(2+2d))$. The same intermediate bound falls short at equality and above. A degree-four table already recovers $1/100$ for unary formula bits. In the original literal units, the cubic construction works for every $0<c<1/80$.

### Paying for the threshold

[PairCost.lean](PairCost.lean) writes the complete pair in polynomial time. Its encoding adds one bit to the lengths of the components.

* A unary threshold gives $P=B+84B^2+2$.
* A binary threshold with $u$ digits and $h$ ones gives $P=B+2u+2h+2\le B+4u+2$. Each zero costs two bits and each one costs four.

Starting from a formula exponent $e$, the comparison $P^c\le B^e$ eventually holds for $c<e$ with binary thresholds or $2c<e$ with unary thresholds. A fixed prefix of zeros and an NP language that discards that prefix make the comparison apply even to the empty input. At and beyond each cutoff the reverse strict inequality holds on every formula. This explains the last two columns for this specific budget.

## Source map

| File | Key declarations |
|---|---|
| [Names.lean](Names.lean) | `compact_relabel`, `compact_tight`, `minimax`, `downstream` |
| [Unpacked.lean](Unpacked.lean) | `original_examples`, `separation`, `no_branch_match`, `unpacked_slow`, `compact_fast` |
| [BitGap.lean](BitGap.lean) | `cubic_certificate`, `certificate_limit`, `binary_limit`, `strengthened_literal`, `recover_proof_search`, `recover_hardness` |
| [Repaired.lean](Repaired.lean) | `proof_search_for_coded_names`, `linear_search`, `triples_ratio`, `both`, `both_hardness` |
| [PairCost.lean](PairCost.lean) | `unary_exact`, `binary_exact`, `transfer`, `ranges`, `unary_obstruction`, `binary_obstruction` |

Upstream note 174 contains the paper statement in [tex/lifting.tex](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L107-L124) and the formal specifications in [lean/DenseCNF/Statements.lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L115-L150). The depth, table and names are in [lean/DenseCNF/ProofSearch/Reduction.lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Reduction.lean#L54-L79). The final comparison is in [lean/DenseCNF/ProofSearch.lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch.lean#L16-L46).

## Reproduction

Start at the root of a clean upstream checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Use Lean 4.34.1 and set AUDIT to the absolute path of this audit repository.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build DenseCNF.ProofSearch Shared.Complexity.PolyTime.Binary.Digits Shared.Complexity.PolyTime.Calculus.Matrix
lake env sh "$AUDIT/note-174-bits/replay.sh" "$SOURCE"
```

The [runner](replay.sh) checks all five modules against the upstream definitions. The [79 axiom reports](expected.log) list only subsets of `propext`, `Classical.choice` and `Quot.sound`. If the pinned dependencies have already been compiled, set LEAN_PATH and run the shell script directly.
