# Note 191 · Can an invalid product pass the matrix test?

**Verdict.** We found no failure in [Theorem 1.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/intro.tex#L30-L36). It concerns membership in a fixed finitely generated semigroup of integer matrices, with the input promised to lie in the affine group or in $\mathrm{SL}_3(\mathbb Z)$. The [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Statements.lean#L32-L37) uses the same generators for both promises. We checked the reverse implication on an entire line of targets, including values outside the [original reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3.lean#L24-L46). This complements the earlier [two-by-two review](../../decision-problems/OneEntry.md).

**Stronger test.** There exists one fixed finite set of affine generators for which, for every integer $t$,

$$
T(t)=
\begin{pmatrix}
-195&472&t\\
-88&213&0\\
0&0&1
\end{pmatrix}
\quad\text{is a nonempty product}\quad
\Longleftrightarrow\quad
t=12\cdot 2^n\text{ for some }n\ge0\text{ on which }M\text{ halts}.
$$

Here $M$ is [one fixed two-counter machine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Minsky.lean#L184-L191) with undecidable halting set and empty counters on halting. Even the targets $T(12k)$ all belong to a **single conjugacy class** in the integer affine group. We derived this stronger claim on paper by adding a fixed check to the simulated machine.

## What the original construction accepts on the line

Write $(h,v)$ for an [affine matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Group.lean#L49-L70) with linear part $h$ and translation $v$. First leave the machine arbitrary and start the run at its designated initial control state. Consider the target
$\gamma_{\rm start}^{-1}(I,t e_1)\gamma_{\rm end}$
of the [wrapped graph](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Wrappers.lean#L22-L44). Its exact membership condition is

$$
t=6\cdot 2^x3^y,\qquad
\text{the run from counters }(x,y)\text{ reaches halt with both counters zero}
$$

for some nonnegative integers $x,y$. Three possible sources of false positives need attention.

1. **Disconnected products.** A successful word can break the graph’s adjacency rule. Insert two inverse finish loops immediately after the initial edge. They cancel but break adjacency. The [paper takes a shortest word](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L165-L179). Lean [deletes identity stretches](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Wrappers.lean#L70-L94) and [recovers a path for any translation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Wrappers.lean#L118-L156). In detail, each maximal path contributes its two endpoint letters and a reduced shear word. If the endpoints coincide and that word vanishes, the path has identity label and was removable. Otherwise both endpoint letters survive. Adjacent paths have different boundary vertices. The [free basis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Free.lean#L75-L83) therefore forces just one path, since the target has exactly two letters in its linear part. This also excludes the empty product even when $t=0$.

2. **Nonmultiples of six.** By [path extraction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Graph.lean#L132-L172) the translation comes from a nonempty list of positive guesses following the rules. The start is a running state, and [only halt admits the empty list](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Graph.lean#L52-L57). Crucially, [`leaves_cons`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L61-L77) takes an arbitrary integer $X=t$ and incoming carry $z=0$. It yields $t=6a_1+u$ and a tail with parameters $(6b_1+w,z')$. If $(u,w)\ne(0,0)$, the [active bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L115-L132) gives $6b_1+|w|\le196|z'|$. That is [impossible for the tail](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L134-L162), since $b_1>0$. Thus $t=6a_1>0$. Only now apply [`correct_of_leaves`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L163-L176) to recover all ratios, consecutive guesses and the final value 1. Applying the lemma for integer $N$ directly to $t/6$ would have assumed divisibility.

3. **Extra factors in the packed input.** Each [ratio](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Machines.lean#L32-L49) multiplies or divides by 2 or 3, or leaves the number unchanged. Starting from $a_1$, the factor coprime to 6 persists to the final 1. Hence $a_1=2^x3^y$. The [computation equivalence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Graph.lean#L78-L101) applies to an arbitrary starting configuration. Conversely, a run ending at zero gives correct guesses, [a path](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Graph.lean#L117-L130) and [the required translation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L178-L189). Right-multiplying by [finish loops](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Graph.lean#L176-L195) cancels its linear part while preserving the translation.

## Restricting the inputs without changing the decision problem’s quantifiers

Prepend two tests to $M$. Check that counter two is zero. Then decrement counter one, requiring that it was positive. Send each failed test to a fresh state incrementing forever. These are [allowed instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Machines.lean#L113-L122). The run from $(x,y)$ now succeeds precisely for $y=0$, $x=n+1$ and $M$ halting on $n$. This gives exactly $t=12\cdot2^n$ on the line above.

Use the [paper’s vertex numbering freedom](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L157-L170) to assign 1 to start and 2 to end, with distinct larger numbers elsewhere. Lean chooses an unspecified enumeration. The argument needs only injectivity. Conjugate all generators and targets by $\gamma_1$ on the left and $\gamma_1^{-1}$ on the right. The [wrapper formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Free.lean#L16-L22) gives the fixed linear part

$$
L=\gamma_2\gamma_1^{-1}=
\begin{pmatrix}-71&162\\-32&73\end{pmatrix}
\begin{pmatrix}21&-50\\8&-19\end{pmatrix}
=\begin{pmatrix}-195&472\\-88&213\end{pmatrix}.
$$

The translation is $t e_1$, and $\det L=1$ puts every target inside both promises. Since $(I-L)(159,66)^\top=(12,0)^\top$, the translation $H=(I,(159,66)^\top)$ satisfies $H^k T(0)H^{-k}=T(12k)$. The conjugations specify inputs in the ambient group. They give no inverse operations to the semigroup. A decider even on this orbit would decide halting by setting $k=2^n$.

## Reproduction and limits

Run `python3 -B check.py | diff -u check.log -` with Python 3.10+. The [integer checker](check.py) tests all 266,304 residue-legal lists of one to three guesses with both counts in 1 through 4. It finds 58 axis hits, exactly the correct lists. It also checks inverse-loop insertions, the [sign-error control](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L115-L117), a guarded toy machine and 401 conjugates. See [the replay](check.log). The bounded checks exercise the algebra. The infinite conclusion relies on the pinned source results and the deductions above. We did not rebuild Lean or formalize the stronger claim.
