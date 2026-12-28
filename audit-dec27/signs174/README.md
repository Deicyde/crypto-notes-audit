# Note 174 · Four sign changes can separate short proofs from exponentially long ones

**Theorem 11.7 survives.** We checked whether the reduction could be conveying its answer through the formula length, variable names, or even the full pattern of which variables occur together. All of these can be fixed in advance for each input length.

For any language in NP there is a polynomial-time map taking $x$ to two unsatisfiable formulas $A_x,B_x$. The first always has an ordinary resolution refutation of at most $112N$ lines. For the second,

* if $x$ belongs to the language, there is also an ordinary resolution refutation of at most $112N$ lines,
* otherwise **every** resolution-over-parities refutation has at least $2^{N^{1/100}}$ lines.

Here $N$ is their common number of literal occurrences. The formulas agree in **every variable position**. Even the number of positive literals in each clause and the positive and negative counts of each variable agree. They differ in exactly **four signs**, or exactly **twelve bits** at the same positions of their equal-length unary encodings for a given input length. We can take $N$ large enough that the cases are disjoint.

This strengthens the [paper’s theorem][paper]. The [formal theorem][main] has the same two proof bounds and uses the encoded input length for running time. [Finding 71](../../note-174/README.md) concerns changing that time convention. The [earlier matched pair](../paired174/Review.md) concerned the inputs to an arbitrary valid reduction. Here we control the *outputs* of a particular reduction.

## What depends on the input?

First construct a map for any NP language on binary strings $b$ of length $d$. The gap will hold for this map, with the easy case precisely where $b$ belongs to the language. The formulas for **all** strings of the same length have the same ordered variables and sign counts as above. If two inputs differ in $h$ positions their outputs differ in $4h$ signs and $12h$ tape bits. Apply this construction to the language that accepts every $0x$ and accepts $1x$ exactly when $x$ belongs to the desired language. Use $0x$ and $1x$ for the two outputs.

For the literal Theorem 11.7 one may instead use the NP language of encoded satisfiable formulas of width at most three. Take $d$ to be the bit length of the encoded formula. We ensure $N\ge d$, so the required lower bound on output length follows.

### Fixing the verifier before seeing the bits

Use a polynomial-time verifier with a polynomial witness length depending only on $d$. Short witnesses can be padded using a delimiter before the witness, as in [the source verifier][verify]. Bound their length by a polynomial in $d$ uniformly over the strings of that length. This is possible since their list encodings have linear length. Generate one Boolean circuit with both input and witness bits exposed. In [the uniform netlist construction][net], use the unary length as the outer parameter and both bit vectors as the argument. Hardwiring $b$ into the generator at this point would lose the fixed layout.

Introduce one variable per gate, impose its truth table with clauses forbidding the inconsistent triples, and require the output and constant wires to have the correct values. These are [the gate constraints][cook]. Remove repeated copies of a literal within each clause. All this depends only on $d$. Finally add one unit clause fixing each of the $d$ exposed input wires. Only the signs of those units depend on $b$. The resulting width-at-most-three formula has a solution precisely when a witness exists.

Pick the tree depth $n$ as a fixed polynomial in $d$, large enough to exceed the number of template clauses, every variable index and the [source cutoff][large], and at least $\max(d,1)$. Use [the Lean address length][address] $\ell$ and $s=2^\ell$, so $4n^3\le s\le8n^3$. Fill the remaining addresses with the [two-literal tautology][pad]. These choices meet the actual hypotheses of the tree construction. We use its lemmas at this fixed depth, without requiring the source’s particular function computing the depth of an arbitrary input.

### Where one bit is used many times

In the [source formula][formula] the pointer clauses are fixed. A table literal contributes one leaf clause at every leaf address and each of the four selector copies. Thus a single input unit has $4s$ uses. For one such use write $L_0,L_1$ for the leaf clauses corresponding to its two possible signs. The last sign **inside** each $L_j$ is the negation of the unit sign $j$, as in [leafClause][leaf].

Introduce fresh variables $x_i,y_i$ for each input position, and two shared fresh variables $z,u$. We write $v^a$ for the literal satisfied when $v=a$. Replace each affected leaf by the two fixed clauses
$$
(\neg x_i\lor L_1),\qquad (x_i\lor L_0).
$$
Keep every other clause. Add $(\neg z\lor u)$ and $(\neg z\lor\neg u)$ to force $z=0$. For each bit $a=b_i$ add
$$
(x_i\lor y_i),\quad(\neg x_i\lor\neg y_i),\quad
(x_i^a\lor y_i^{1-a}\lor z),\quad
(x_i^{1-a}\lor y_i^a\lor\neg z).
$$

The first two clauses force $x_i\ne y_i$. With $z=0$ the third forces $x_i=a$, while the fourth is already true. Exactly one guarded leaf remains for each use. The original tree formula is [unsatisfiable for $\ell<n$][unsat] regardless of the input. Any satisfying assignment of the enlarged formula would satisfy the original one by [projects](Switch.lean), which is impossible.

Every clause has distinct variables. In a pointer clause the two levels are different, and selector, pointer and string bits have different tags. A leaf uses distinct pointer coordinates and a single string bit. The new variables are all fresh. Number the old variables by [the source injection][number], then use distinct larger unary names for the new variables, with every $y_i>0$. The entire output, including these unary names, is polynomial in $d$. The template, indices and gate list can all be enumerated in polynomial time.

## Checking both proof directions

**Short proofs.** The [original ordinary resolution proof][short] takes at most $112N_0$ lines for the old length $N_0$. Use three lines to derive $\neg z$. For each position enter the first ternary clause, resolve away $z$, enter the binary clause with both signs equal to $a$, and resolve away $y_i$. This derives $x_i^a$ in four more lines. Two lines per affected leaf suffice to enter its active guarded version and recover the old clause. Then reuse the old proof, using the [source weakening rule][resolution] for any occurrence of a recovered axiom. [Easy.lean](Easy.lean) proves an exact additional line count of
$$
3+4d+8sd.
$$

**Long proofs.** Set $z=0$, $u=0$, $x_i=b_i$ and $y_i=1-b_i$. All the added control clauses and the inactive leaves disappear. Removing false literals returns precisely the old clauses, up to the fixed ordering chosen to group them. Permuting the input clauses preserves all axiom memberships. [Switch.lean](Switch.lean) proves the exact residual identity for these grouped lists and uses the [earlier restriction proof](../../v1-audit/174/Restrict.lean) to transform any [parity refutation][parity] into one of the original formula with no more lines. In particular the proof may use auxiliary names in its intermediate equations. Restricting only the input clauses would not justify this step.

**Keeping the exponents.** Let $A$ be the total number of literal occurrences in the table, counting its default entries. At most $n$ addresses hold template clauses, each of width at most three. Every padding clause has width two. Counting the $d$ input units gives $d\le A\le2s+n$. By the [original counts][counts] the pointer part has $64n^2s^2$ clauses of length $\ell+6$. There are $4sA$ original leaf clauses of length $\ell+3$. We replace $4sd$ of them by twice as many of length $\ell+4$. The extra control clauses contribute $10d+4$ literal occurrences. Thus
$$
N-N_0=4sd(\ell+5)+10d+4\ \ge\ 3+4d+8sd.
$$
This retains the factor 112. With $d\le n$ and $4n^3\le s$, [Cost.lean](Cost.lean) gives
$$
N\le(64n^2+12)s^2(\ell+6).
$$
This is the very same upper bound used by [the original comparison][large]. Thus [the lower bound before conversion][hard], taken at $L=n^3$, pays for $2^{N^{1/100}}$ even on the enlarged formula. The [downstream approximation proof][gap] still has a common threshold $112N$ depending only on input length. This also answers the possible zero-threshold objection to the bare existential statement, since this reduction has positive and arbitrarily large thresholds.

## Why four signs and twelve bits?

Only the two ternary clauses change. Each exchanges two opposite signs. [Profile.lean](Profile.lean) proves equality of the ordered variable lists and positive counts per clause, and of total counts for every test on a signed literal. Four is the minimum positive number of changes possible under these constraints when variables do not repeat inside a clause. A changed clause needs at least two changes with opposite signs, on different names. Both names must be balanced again elsewhere.

In the [tape representation][encoding], false takes one bit and true takes three. The two changed signs in a clause have the same total length before and after. The bits in between can move. The [unary name][unary] $y$ is $(10)^y0$. [Tape.lean](Tape.lean) proves that the changed interval has exactly six unequal positions if $y>0$, and four if $y=0$. [Bits.lean](Bits.lean) then proves the distance formulas on the **whole serialization**, including all the fixed blocks. Distances here count unequal positions on equal-length tapes.

In particular, given a string length, every output bit of this map is constant, a copy of one input bit or its complement. This conclusion concerns the written formula. It gives no algorithm for finding a short proof.

## Replay and limits

From this directory with Lean 4.34.1, Python 3.10 or newer and a source checkout containing the pinned Git object, run

```sh
sh replay.sh /path/to/crypto-notes > run.log
cmp run.log verified.log
```

The [runner](replay.sh) builds the pinned CNF, derivation and resolution modules in a fresh directory. It uses the [existing extraction](../names174/tape.sh) of the exact encoding definitions with a local list injectivity proof, and rebuilds the [restriction lemma](../../v1-audit/174/Restrict.lean). It rejects placeholders and warnings, checks [52 axiom reports](expected.log) and runs [the finite tests](check.py). We separately compiled [Tape.lean](Tape.lean) with the original encoding module and obtained the same [twelve reports](Tape-native.log). See the [combined log](verified.log). To repeat that extra comparison with the pinned modules already on `LEAN_PATH`, run `sh check-tape.sh /path/to/crypto-notes native > native.log` and compare it with `Tape-native.log`.

The [finite results](check.log) include 149,796 assignments, 651 pairs of bit vectors and a small instance with 9,374 clauses. It checks both values of the free auxiliary $u$, all 28 formula pairs, the local proof steps, the sign counts and tape distances. It uses a fixed numbering in place of the source enumeration and $n=3$, $\ell=2$, outside the large-depth regime.

The construction of the verifier template, its uniform running time, the identification and counts of affected source rows and the final application of the source’s real exponent bound are written arguments. The new Lean checks prove the transformations for arbitrary supplied clause lists satisfying their stated hypotheses. They do not rebuild the full upstream proof-search theorem.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L107-L119
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L115-L137
[verify]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Circuit/Verifier.lean#L13-L36
[net]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Circuit/Netlist.lean#L61-L67
[cook]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Circuit/CookLevin.lean#L24-L60
[formula]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Formula.lean#L28-L50
[leaf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Formula.lean#L41-L44
[unsat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Formula.lean#L90-L107
[counts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Formula.lean#L111-L133
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Reduction.lean#L29-L50
[number]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Reduction.lean#L16-L25
[address]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Reduction.lean#L62-L79
[large]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch.lean#L16-L46
[short]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Satisfiable.lean#L68-L77
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Unsatisfiable.lean#L86-L90
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L47-L59
[resolution]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Resolution.lean#L11-L19
[parity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L25-L37
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L15-L67
[unary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L96-L122
