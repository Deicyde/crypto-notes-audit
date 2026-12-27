# Note 155 · Can an unattained minimum supply a lower bound?

**Finding 67 affects the documentation of five minimum sizes. Neither headline lower bound relies on the empty-set convention.** Both follow directly for individual programs. In fact, the constant $1/20$ used in the Lean proofs works for **every positive** word parameter $b$ and matrix order $k$.

## Where existence is needed

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/models.tex#L6-L18) uses finite bit strings. The [five definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L119-L142) also accept infinite input index sets, where the least size of an empty collection defaults to zero. As the [earlier audit](https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/findings-66-68/Minima.md#L5-L21) shows, this happens precisely when no finite set of positions determines the predicate.

The [attainment theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L43-L54) assumes a finite input index. A [decision tree](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Constructions/EveryFunction.lean#L9-L22) with exactly one accepting path on each yes input supplies witnesses. [Each use of the minimum as a member](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Models/LeastSizes.lean#L45-L85) has an existence proof, including for arithmetic and span programs over infinite fields. The [comparison of models](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Models.lean#L99-L111) and the [separations between families](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L156-L183) stay on finite inputs. The [cover lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Statements.lean#L81-L84) permits arbitrary input indices but requires an actual network and produces an actual finite cover.

## Theorem 1.1 without minima

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/rank.tex#L3-L10) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Functions.lean#L14-L21) use $m=2^b$ words of $2b$ bits, so $n=2bm$. Take any eligible acyclic program. [Give every edge weight one](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Basic/Networks.lean#L127-L140). Over the rationals a nonzero path sum means acceptance by reachability. Over the two-element field it means odd parity. The labelled edges stay the same. Apply the [per-word bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/TwoEqualWords.lean#L47-L65) and [sum over disjoint words](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Basic/Networks.lean#L78-L83) to get
$$
S\ge m(0.27b\sqrt{m-1}-1).
$$

[The formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/TwoEqualWords.lean#L87-L94) uses $b\ge15$. For $b\ge4$, divide the displayed bound by $mb\sqrt m$. The result is at least $0.27(15/16)-1/16=61/320$. The claimed $n^{3/2}/(20\sqrt{\log_2 n})$ divided by the same quantity is at most $2^{3/2}/20$, since $\log_2 n\ge b$.

For $1\le b\le3$, every bit can change the answer. Make its word and one other word zero, with the remaining words distinct and avoiding both zero and the single-bit flip. Flipping the bit removes the only collision. Thus every bit labels an edge, and $S\ge n$ suffices since $4\le n\le48$.

## Theorem 1.2 without minima

[Expanding affine labels into parallel edges](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Models/AlgebraicPrograms.lean#L18-L39) gives one charged edge per nonzero variable coefficient. [The determinant proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Determinant.lean#L144-L163) uses exact values on Boolean matrices over every field. The Boolean arithmetic minimum in finding 67 records only which inputs give a nonzero value. With $h=\lfloor k/2\rfloor$, [Theorem 7.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/determinant.tex#L3-L7) gives
$$
S\ge k(0.27h^2/\sqrt{2h-1}-1).
$$
For $k\ge25$, use $h\ge12k/25$ and $\sqrt{2h-1}\le\sqrt k$. Then $S/k^{5/2}\ge0.27(12/25)^2-1/125>1/20$.

For smaller positive $k$, each matrix entry changes the determinant on some permutation matrix. Choose a permutation using the entry, then set that entry to zero. The value changes from a unit to zero in every characteristic. Thus all $k^2$ variables occur, which already implies $S\ge k^{5/2}/20$ throughout this range.

The bounds for every positive parameter are written deductions from the pinned results. No new Lean build was run.
