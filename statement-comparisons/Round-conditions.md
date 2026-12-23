# Note 216 · Two tables separate the paper's test from Lean's

The paper and Lean both check lower bounds on the probabilities of messages passed along a tree. **Each one-round inequality accepts a sequence of tables the other rejects.** This concerns the test for going from one round to the next. The [authors disclose changes to the sums](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/README.md#L44-L50). The examples below show why the two tests cannot be substituted for one another.

The examples use synthetic inputs to [Lemma 7.6, equation (7.7)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L104-L119) and to [`LeadsTo` with both inputs set to the previous table](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L148-L172). The programs generate their own tables. Neither example challenges the main bisection bound.

**Impact on Theorem 1.1.** The [follow-up](https://github.com/Deicyde/crypto-notes-audit/blob/main/findings-56-58/Transport58.md) reproduces a mismatch on the actual first round for both colors. It explains how replacement tables preserve the needed lower bounds. The [two same-color estimates](https://github.com/Deicyde/crypto-notes-audit/blob/main/findings-56-58/Endpoints.md) alone suffice for the theorem.

## How to read the examples

Use the red case, with η = 1. A table entry pₖ(x,z;m) is indexed by a round k from 0 to 240, two grid points x and z, and a message m from −5 to 5. Every unlisted entry is zero. In the paper the grid spacing is δ = 1/32. [Lean stores integer grid indices and multiplies entries by δ](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L17-L25). Thus p₁(0,8.5;5) = 10⁻⁶ becomes a mass of 10⁻⁶/32 at indices 0 and 272.

Both examples use the [Gaussian parameters and message rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L14-L31). Write φₛ for the normal density with standard deviation s. We have τ = 3/64, σ = 1/8 and β² = (1−τ²)/2. The [grid weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Grid.lean#L12-L33) use κ = 1−2·10⁻⁹. A pinned red vertex (label +2) always sends 5.

Only the first transition needs a positive lower bound. Every later target is zero and every summand is nonnegative. At the first transition each threshold from −4 to 5 includes the same target mass. Both tables respect the total density bound since φ₁(0) > 1/3. The initial table has no mass above −5.

## A. The paper accepts. Lean rejects.

| Round | x | z | Message | Paper entry |
|---|---:|---:|---:|---:|
| 0 | 0 | 6 | −5 | 1/4 |
| 1 | 0 | 8.5 | 5 | 10⁻⁶ |

**Paper.** Keep just the term with y = 6, x′ = x″ = 0, label +2 and incoming messages −5. Both input factors read the entry 1/4. The label has probability greater than 1/2 because 6 exceeds the pinning threshold 115/64. Since 192 < 272β < 193, the distance between 6 and 8.5β is less than δ. Thus φτ(0) > 7 and φτ(6−8.5β) > 3, using √(2π) < 3 and exp(−t) ≥ 1−t. With κ > 1/2 this one term contributes more than

(δ/2)³ · 7 · 3 · (1/2) · (1/4)² = 21/8,388,608 > 10⁻⁶.

**Lean.** The [three summation indices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/GridSums.lean#L13-L27) each run only from −176 to 176. Thus y ≤ 5.5 in the paper's units. Every outer Gaussian is at least 0.5 away from its center 8.5β. Its exponential factor is below exp(−56), since (0.5/τ)²/2 > 56. The prefactor κ²δ/(τ√(2π)) is less than 1. Every inner weight, probability and scaled input mass is at most 1, including the [special replacement at pinned vertices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L104-L115). There are [four labels and eleven choices for each message](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L70-L78). Even counting them all, the right side is less than

353³ · 4 · 11² · (2/5)⁵⁶ < 10⁻⁶/32,

where exp(1) > 5/2. Hence the required target fails.

## B. Lean accepts. The paper rejects.

Set p₀ to zero everywhere. The **only** nonzero entry is p₁(0,0;5) = 10⁻¹⁰⁰.

**Paper.** Every term in J₀ contains two factors from p₀. All vanish, so (7.7) cannot permit a positive entry.

**Lean.** For pinned labels [`heardBy`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L104-L115) replaces both incoming tables with [the full density on message −5](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Rounds.lean#L54-L68), regardless of p₀. Take y = x′ = x″ = 0 and the pinned red label. It [sends 5](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule/Messages.lean#L15-L21). Each of its two noise weights exceeds 7δ/4 and each replacement mass exceeds δ/3. The label probability exceeds 3⁻¹²⁹. Indeed, a standard Gaussian between 15 and 16 suffices because 15σ > 115/64, and its density on that unit interval is at least exp(−128)/√(2π) > 3⁻¹²⁹. This one term therefore exceeds

(7δ/4)² · (δ/3)² · 3⁻¹²⁹ > 10⁻¹⁰⁰/32.

The replacement is justified because a pinned vertex ignores incoming messages. This is why a valid lower bound in Lean can use information missing from the original table.

## Verification and scope

[Python check](note216_rounds.py) · [Expected output](note216_rounds.log)

Run `python3 -B note216_rounds.py`. The script checks the rational inequalities above. The Gaussian bounds and the connection to the two source definitions are mathematical arguments given here. It does not build the upstream Lean project.

If the paper and Lean are meant to be compared step by step, document the two tests separately. A table satisfying one test requires a fresh check against the other. The published proof uses its own tables and proves the required conclusion.
