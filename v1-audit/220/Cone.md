# Note 220 · How close can a quantum entropy table get to the witness?

**The separation in [Corollary 1.2][corollary] survives limits, arbitrary finite dimensions and additional systems.** We calculated how much the [Vámos witness][witness] would have to change to pass the published inequality in every ordering. Even letting all entries move together, some entry must change by at least **$2/62{,}800{,}043$ bits**. An intermediate bound in the formal proof increases that guarantee by a factor of more than 439.

The following distances are exact for the indicated tests imposed on tables satisfying the basic inequalities. They give **lower bounds** on the distance to the actual quantum entropy cone. We do not claim the tables attaining these distances are quantum.

| Test on every choice of 28 distinct systems in order | Distance in maximum absolute error, in bits |
|---|---:|
| [Theorem 1.1][theorem], $\mathrm{ZY}+100000\Delta\ge0$ | $2/62{,}800{,}043$ |
| [Upstream intermediate result][copies], $\mathrm{ZY}+35696\epsilon\ge0$ | $2/142{,}827$ |
| [Revised calculation](Bound.md), $\mathrm{ZY}+32592\epsilon\ge0$ | $2/130{,}411$ |
| [Earlier written estimate](../../note-220/Losses.md), $\mathrm{ZY}+16640\epsilon\ge0$ | $2/66{,}603$ |

Here $\Delta$ is the sum of the [172 directed conditional entropies][penalty] within the four families, and $\epsilon$ is their maximum. Only the first row uses the linear inequality as stated in the paper. The [replacement proof](Comparison.md) gives $32592=84\cdot388$.

## Why the formal separation carries over

[Lean includes the empty set][definitions] as an entropy coordinate and fixes its value to zero. Inserting that zero or dropping it preserves distances and limits. Each [state][state] has its own tuple of finite dimensions. A zero dimension would force trace zero, and [the code derives nonemptiness][nonempty] from the density condition. Choosing a basis identifies any finite-dimensional system with the corresponding coordinate space.

For $n\ge28$, use six sites of color A, six B, eight C and eight D. Give every remaining site any of these four colors. The witness $V$ assigns zero to the empty set, two to a set of one color, three to a set of two colors except AB, and four otherwise. The [extension in Lean][extend] gives the extra sites colors through a left inverse. Distinct sites may share a color. The witness is monotone and submodular, even after colors are repeated, so it satisfies both basic inequalities. On the designated 28 sites it has $\mathrm{ZY}=-1$ and all 172 penalty terms vanish.

On a quantum state, [discarding sites][restrict] gives exactly the required entropies for every injection of the 28 sites. The [quantum cone][cones] uses the closure of the entropy vectors, allowing dimensions to grow without bound. For fixed $n$ each displayed test is continuous in the finitely many entropy entries, including the maximum of the 172 terms. [Taking the closure][closure] preserves each test. The proof needs neither a limit density matrix nor an assumption that a single state realizes every positive multiple of its entropy vector.

## A lower bound that accounts for the basic inequalities

Suppose a basic table $S$ is within $t$ of $V$ on every set. Test the designated sites in their original order and again after swapping the A and B families. The penalty is unchanged. Average the two [Zhang–Yeung expressions][definitions] and add the nonnegative $I(a;b)/2$. Writing $ac$ for $S(\{a,c\})$ and similarly for other sets, the result is

$$
F=2(ac+ad+bc+bd)+3cd-\tfrac32 ab-2c-2d-\tfrac52(acd+bcd).
$$

The singleton terms for A and B cancel. Thus $F(V)=-1$ and $F(S)\le-1+43t/2$ by summing the absolute coefficients. For either penalty $P$, passing both tests implies $F(S)+CP(S)\ge0$.

Every directed term is at most $2t$, giving $\epsilon\le2t$. For $\Delta$ we can improve the direct sum bound. Pair the six A sites with the six B sites. For each pair, subadditivity gives $S(a_i)+S(b_i)\ge S(a_i b_i)\ge4-t$. In the A and B contributions each singleton is subtracted five times. Those contributions sum to at most $60(2+t)-30(4-t)=90t$. The other 112 terms cost at most $224t$. Hence

$$
t\ge\frac{2}{43+2C b},\qquad
b=314\text{ for }\Delta,\qquad b=2\text{ for }\epsilon.
$$

## An exact test of sharpness

For either choice of $b$ and any $C\ge15$, set $t=2/(43+2Cb)$. Then $0<t\le1/50$. Modify $V$ as follows.

| Set | New entry |
|---|---:|
| Empty | $0$ |
| A single A or B site | $2-t/2$ |
| A single C or D site | $2-t$ |
| Two or more sites of one color | $2+t$ |
| Exactly two colors other than the pair AB | $3+t$ |
| AB or at least three colors | $4-t$ |

The largest entrywise change is $t$. To check monotonicity and submodularity, add one new site to a set, then compare its gain when a second new site was already present. The first gain must be at least the second and both must be nonnegative. These inequalities imply the set inequalities by adding sites one at a time. Only 20 starting cases matter, the empty set, four singletons, four repeated colors and eleven supports of size at least two. The [exact check](cone.py) verifies every ordered pair of colors, including repeats, at both endpoints $0,1/50$. All gains are affine in $t$, so this proves the claim throughout the interval.

It remains to check **all injections**, since an ordering different from the original could separate the table more strongly.

* A family containing two colors has a directed term of at least one. All terms are nonnegative by monotonicity. Also $\mathrm{ZY}\ge-I(c;d)\ge-2$, so both tests pass.
* Otherwise each family has one color. There are $4^4=256$ assignments, allowing different families to use the same color. At $t=0$ only four have negative ZY. They assign A and B to the first two families in either order, and C and D to the other two in either order. For these, the modified table has $\mathrm{ZY}=-1+43t/2$ and $P=bt$, giving equality.
* In the other assignments the original ZY was nonnegative. It decreases by at most $22t$, the sum of the absolute coefficients times $t$. Every directed term is at least $3t/2$, enough for $C\ge15$.

These checks allow even assignments that might require more sites of a color than are available. They prove sharpness for every $n\ge28$. The calculation concerns injections of individual sites only. Further conditions on quantum states can increase the distance.

Run `python3 -I -B cone.py` and compare with [the output](cone.log). The script checks the coefficients, set inequalities and all color assignments using rational arithmetic. The distance argument is a written proof.

[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L28-L38
[corollary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L40-L44
[witness]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L49-L77
[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L32-L50
[state]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L16-L26
[penalty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L63-L90
[cones]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L93-L99
[nonempty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Systems/Entropy.lean#L35
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Systems/Entropy.lean#L51-L73
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Cones.lean#L28-L41
[closure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Cones.lean#L43-L60
[copies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L53-L68
