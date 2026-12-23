# Finding 57 · A real circuit wire where the two row tests disagree

For all sufficiently large [standard games](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L136-L153), there is a binary AND/OR circuit computing WIN with an essential wire $g$ where the paper deletes **every** score-one row and Lean retains a fraction tending to **one**. Every one of those rows survives **all earlier wires** under both rules. Half the columns score zero at $g$, and at least $1/2-o(1)$ of all columns both score zero and survive through that step.

This occurs within a polynomial number of wires, counting every input and both constants. The circuit can have size at most the monotone Boolean optimum plus a polynomial, a ratio tending to one by the [Boolean lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits.lean#L51-L56). Alternatively the same prefix occurs in a complete polynomial-size monotone real circuit, whose later wires can take many values.

The [earlier example](https://github.com/Deicyde/crypto-notes-audit/blob/6aea27a0ef7cd4456c11ec8cc17941238f933113/finding-57/First-leaf.md) used an abstract leaf. Here the node is the [evaluation of the same circuit wire on the row and column encodings](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits.lean#L24-L40). The [companion proof](Protection.md) constructs the prefix. The discrepancy changes the pruning history. It leaves both lower bounds intact.

## Which test changes?

Write $M=2^k$, $N=1+(w+1)n$, and $2r=LM$. A [row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L92-L115) gives each vertex one of $2r$ labels, a copy and a potential. At each node we test a row against the previously surviving rows whose score is at least its own. Pin at most $w$ positions to their labels. For every subset of these pins, including the empty one, lower the potentials in that subset by a common positive integer, leaving the rest unchanged. The amount may depend on the subset.

For each such choice we need a distribution on eligible rows matching the resulting pins. Prescribing any $j$ further labels must have probability at most $r^{-j}$. [The paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L7-L25) requires the uniform distribution on a nonempty subset. [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L14-L22) permits any probability law. In [Shiftable](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L13-L34) only the pinned labels have to match the shifted row. We iterate these tests from the whole space, following [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L97-L104) and [the Lean induction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L67-L90).

## The generated triangle

The [prefix construction](Protection.md) gives a power of two $A$ polynomial in $w$ and $U=M/(4A)$. Let $B$ denote bit $k$, counting from zero, of the start word at copy zero. On rows $B=1$ exactly for root copy zero and positive root potential. On columns it is zero exactly when the potential there is zero or exceeds $M$, by the [offset and start weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L75-L115).

The wire $g$ has score one exactly on a set $T$ of rows and agrees with $B$ on every column. Its triangle is precisely $T\times\{B=0\}$. On arbitrary Boolean inputs $g\le B$.

* The root and $w-1$ vertices of layer two are the control positions. Each has copy zero and independently takes potential $p_*-hA$ for $0\le h<U$, where $p_*=3M/4+A/2$.
* Six other vertices of layer two are active. The remaining $D=N-w-6$ positions form a suffix with exactly $r^D$ possible strings. Given any suffix, the six active positions admit the $r^6+2$ words constructed below, relabeled injectively at each position. The suffix choices and relabelings are independent of the control indices $h$.
* Uniform sampling of the suffix costs a factor at most $1/r$ for each prescribed suffix position. This follows by sequential sampling with exactly $r$ distinct, equally likely choices at each step, even when the lists depend on previous choices.

### Six positions with less than the full alphabet

Set $s=5r/4$, an integer here. Use digits $0,\ldots,s$ and index the positions by the six edges of the complete graph on four vertices. This smaller alphabet gives room to stay clear of every earlier input-bit deletion. Take the following words.

1. For each edge, put zero there and digits $1,\ldots,r$ elsewhere, omitting the choice of all ones elsewhere.
2. Among words in $\{1,\ldots,s\}^6$ take the first $H=r^6-6r^5+4$ in order of digit sum modulo $s$ (residues starting at zero), breaking ties lexicographically.
3. For each vertex take a special word with zeros on its three incident edges and digit $s$ elsewhere.

The first two classes have $r^6-2$ ordinary words in total. Give each weight one and the four special words weight $1/2$ each. The total is $r^6$.

**Weighted caps.** One prescribed zero has weight $r^5-1+1=r^5$. With further prescriptions, either only ordinary words can match, at most $r^{6-j}$ of them, or only special words, of combined weight at most one. Two prescribed zeros leave at most one special word. Full words have weight at most one.

For $1\le j\le5$ nonzero prescriptions write $d=6-j$. Every sum class has $s^5$ words and $s^{d-1}$ completions of the prescription. The total weight is at most

$$
d r^{d-1}+\lceil H/s^5\rceil s^{d-1}+2
\ \le\ (4/5)^j r^d+d r^{d-1}+s^{d-1}+2\ \le\ r^d .
$$

The last inequality holds for $r\ge64$, since $d+(5/4)^{d-1}+2<10$. Thus the normalized law works conditional on any suffix. Averaging this bound over suffixes meeting any prescribed suffix labels gives all the joint caps.

**Uniform impossibility.** A nonempty uniform subset needs at least $r^6$ words by the six-position cap. If it retains $t$ specials it may delete at most $t-2$ ordinary words. Each edge allows at most $\lfloor(r^6+2)/r\rfloor=r^5$ words with zero there. Each pair of retained specials forces an ordinary deletion at their common edge. These deletions are distinct, requiring $\binom t2>t-2$. This obstruction also holds after adjoining the suffix. Prescribing the entire suffix costs at most $r^{-D}$, so all $r^D$ suffixes must occur with that exact probability. Conditioning on one leaves a uniform subset obeying the six-position caps, which was just excluded.

## Exact effect on the proof

Every control position must be pinned, since $U<r$ possible labels cannot carry probability one under the one-position cap. This exhausts the budget. Under the paper's rule, even the unchanged pins fail. Under Lean's rule, the law above works for every control assignment. Lowering by $A$ handles all subsets unless some $h=U-1$, in which case lowering just that position is impossible. Since the prefix preserved all of $T$, the fractions are exact.

| Quantity | Fraction |
|---|---:|
| Rows in $T$ retained by Lean | $(1-1/U)^w$ |
| Rows in $T$ retained by the paper | $0$ |
| $T$ among all rows | $(U/(LM))^w(1+2/r^6)\,2^{-(N-w)}$ |

The last quantity is far below the per-node allowance $2^{1-w}$. The [column loss](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L85-L90) through any polynomial number of nodes is at most that number times $4^{-w}$. The columns are pruned independently of the rows. No rectangle inside this triangle can have a [state](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L163-L166). The root must be pinned, [safety](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Safe.lean#L23-L35) requires the same potential on the column at that copy, and positive density would give such a column with $B=0$, impossible.

[Theorem 3.4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L75-L79) concerns a **complete** short graph with few scores at every node. The full Boolean circuit is long. The short real completion has later wires with many scores. No claim is made here about a cutting-planes generator. The [general budget argument](https://github.com/Deicyde/crypto-notes-audit/blob/6aea27a0ef7cd4456c11ec8cc17941238f933113/finding-57/README.md) applies to both tests.

[Construction and completion](Protection.md) · [Exact checks](generated.py) · [Output](generated.log)
