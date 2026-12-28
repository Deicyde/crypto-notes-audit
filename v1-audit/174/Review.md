# Note 174 · Does checking a proof already require P = NP?

**No.** We built an [executable Lean checker](Verifier.lean) and proved that it accepts exactly the refutations used in [Note 174][ref]. The checker needs no complexity assumption. The [upstream converse][converse] assumes P = NP even when checking a single inference. The assumption is available there because the goal is to find a proof. It does not enter the main lower bound.

There is a second issue to check. A gap of a factor $R$ does not by itself rule out a numerical estimate accurate to a factor $R$ in either direction. The actual reduction has enough room to handle both errors **at the same exponent $1/200$ used in Lean**.

## What the checker must decide

The [paper][rules] allows a line to be any consequence of two earlier lines. The [formal rule][rule] quantifies over every assignment to the natural numbers. An input proof need not identify its premises. Guessing the assignment or supplying a second proof with extra annotations would change what the algorithm checks.

Take premises $A,B$ and conclusion $C$. A failure has a concrete description. Choose one true equation from $A$ and one from $B$, and require every equation in $C$ to be false. Flipping the right side of each equation in $C$ makes this a system of parity equations. The implication holds precisely when **all** these systems are inconsistent. This includes an empty premise, an empty conclusion, repeated variable names, and two uses of the same line.

[Verifier.lean](Verifier.lean) tests consistency by eliminating each variable in the original occurrence list, even if the same name appears again.

1. An equation’s error bit is its left side added to its right side modulo two. Evaluate its left side on the assignment with just variable $v$ true to read the coefficient of $v$. Two occurrences of the same name cancel.
2. Choose a row with coefficient one. Add it to every row with coefficient one, including itself. If none exists, do nothing. For a fixed assignment, these new error bits equal the old error bits after changing $v$ by the pivot’s error bit. Conversely, the pivot forces exactly this change in any solution that agrees on the other variables. This proves `step_spec`.
3. After the last variable, test the all-zero assignment. Working backwards gives `feasible_spec`. Any assignment can be set to zero outside the original variables. No finite bound on the *values* of the names is needed.
4. For each line, try membership in the input and every ordered pair of older lines. Require the empty clause somewhere in the list. [The upstream list][list] stores the newest line first. The theorems `follows_spec`, `valid_spec` and `refutations` give both directions, including for a proof with unused lines.

**Running time.** Naively concatenating the two variable lists at a row addition could double the length repeatedly. Here adding an occurrence removes one copy if present and inserts one otherwise. The multiplicity of each variable in each resulting row is bounded by its multiplicity in the flattened *original* system. The proofs `start_bound`, `step_bound` and `row_length` establish this bound and preserve the row count. There are at most as many elimination steps as original occurrences. Each row addition uses at most that many list scans. All names are copied from the input. The outer loops over proof lines, candidate premises and pairs of equations have fixed nesting depth. This gives polynomial time in the encoded formula and proof lengths, including on a sequential tape.

## Consequence for the exact minimum

Consider the decision problem “Does this formula have a parity refutation with at most $s$ lines?” Give $s$ in unary, as in the [formal reduction][gap]. The answer is **NP-complete**, with the reductions for hardness producing only unsatisfiable formulas.

* **Membership.** One long line could have arbitrarily many bits. The [compression proof](../../note-174-automation/LineTime.lean#L145-L160) gives a proof with the same line count using at most $s((B+2)((B+1)^2+6)+2)+1$ bits for an input of $B$ bits. Guess just such a string, check the encoding and line count, then run the checker above. Invalid encodings can be rejected directly.
* **Hardness.** The [two alternatives][goal] already separate minimum size at most $s$ from minimum size strictly greater than $s$. Unsatisfiability guarantees [existence of a proof][complete] in both cases.

If P = NP, try successively larger unary budgets until the first success. For that budget, ask whether the guessed proof can have each successive bit prefix, allowing termination whenever the prefix itself is a valid proof. These questions are also in NP by the same length bound. This gives a proof with the minimum number of lines in time polynomial in $B$ and that minimum. It does not require the shortest serialization among those proofs. Conversely the [original implication][necessary] already applies to such a machine, since an encoded proof has at least as many bits as lines.

This separates reading the input, checking a certificate and finding one. The [input-length issue in finding 71](../../note-174/README.md) remains if the original tape is charged only for literal occurrences.

## A two-sided estimate at the stated exponent

Suppose a numerical estimate $a$ for a positive minimum $m$ promises $m/R\le a\le Rm$. For example, $m=1$ and $m=5$ can both return 2 when $R=4$, even though $5>4\cdot1$. The required separation between cases must cover a factor $R^2$.

Use [the specific reduction behind the theorem][reduction] for any language in NP. Increase its integer constant $C$ to at least one and request minimum output length $\max(205,C)^{200}$. This is a fixed padding request for that language. For $N$ literal occurrences put

$$
s=CN,\qquad t=\lceil N^{1/200}\rceil,\qquad R=2^t.
$$

On a yes input, the minimum is at most $s$ by the [conversion without extra lines][gap]. On a no input, every proof has at least $2^{N^{1/100}}$ lines. Combining the integer lemma `room` in [Verifier.lean](Verifier.lean) with the ceiling bound gives

$$
sR^2\le 2^{203t}<2^{(t-1)^2}<2^{N^{1/100}},
$$

where the last strict inequality uses the definition of the ceiling. In particular $N\le t^{200}$, $C\le t$ and $t\ge205$. Compare $a$ with $sR$. Yes inputs give at most this value and no inputs give strictly more. Computing the ceiling needs only integer comparisons with 200th powers. The comparison threshold takes polynomially many binary digits. This covers a two-sided estimate even at the rounded-up factor. The proof uses [Theorem 11.7’s literal count][paper] for $N$. The [separate bit-length review](../../note-174-bits/README.md) explains how other choices change the exponent.

## Reproduction and limits

Run `sh review.sh "$SOURCE"` from this directory with an absolute path to the source checkout. The [runner](review.sh) rebuilds the three relevant pinned shared modules in a temporary directory with Lean 4.34.1. It compares the [eleven axiom reports and two executable checks](Verifier.log). All 5,832 ordered triples from 18 test lines agree with direct evaluation on the four assignments to two variables. The last test distinguishes a valid proof from its reversal and checks missing premises, an empty input clause and an unused newer line.

Lean checks semantic equivalence, intermediate row bounds and the integer inequality through $2^{(t-1)^2}$. The running-time argument, the complexity implications and the final real-exponent comparison are written proofs. This replay does not rebuild the whole note or formalize the checker as a machine in the upstream time model.

[ref]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Converse.lean#L78-L84
[converse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Converse.lean#L39-L57
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/prelim.tex#L11-L26
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution.lean#L11-L37
[list]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L8-L14
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L47-L57
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L130-L137
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L70-L81
[necessary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L59-L87
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/ProofSearch/Consequences.lean#L16-L45
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/lifting.tex#L107-L121
