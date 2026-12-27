# Note 177 · How much precision separates the two row tests?

**Losing one unit in the denominator always suffices in the standard games.** Write $2r=LM$ for the alphabet size and $d$ for the number of free positions after fixing the remembered labels. For every weighted witness in Lean, there is a subset of its support of size **exactly** $r^d$ whose uniform distribution passes every test with $r$ replaced by $r-1$. The two main lower bounds retain their original constants.

**The difference persists under small relaxations.** When $d≥3$, we give a support on which even the denominator $r-1/(40d)$ is impossible for a uniform subset **of any size**. This happens at a legal first leaf, allowing the proof to choose which positions it fixes. Thus for $d≥3$ and $8\mid r$ in these games, $r-1$ is the largest guaranteed **integer** denominator. We do not determine the best real denominator.

## What remains of finding 57?

The [paper][definition] asks for a uniform subset, while [Lean][spread] allows arbitrary weights. Both cap the probability of matching any $j$ prescribed labels outside the fixed positions by $r^{-j}$. The [earlier comparison](../../finding-57/README.md) explains why the proof can separately establish each version. Here we convert *each individual* weighted witness to an almost equally spread subset, keeping the same fixed labels and score cutoff.

The [paper’s two theorems][intro] separate cutting planes with different coefficient budgets and monotone Boolean from monotone real circuits. The [formal statements][cp] and [circuit statement][circuits] choose one explicit family and one constant before the error exponent. [Theorem 3.4][many] supplies a lower bound for both via [refutations][proof] and [circuits][circuit]. Their hypotheses place no condition on how the auxiliary row law is represented.

## Conversion by rounding

A cylinder consists of the words matching a fixed prescription. Write $l=d-j$ for the number of free positions left by a prescription of size $j$. First suppose

$$r>d^3(d+1)(d+2),\qquad r≥d,\qquad r≥2.$$

Scale the weighted probabilities by $r^d$. The resulting vector is in $[0,1]$ by the full-prescription cap. Its sum is $r^d$ and each cylinder has sum at most the integer $r^l$. Freeze every coordinate as soon as it is zero or one. In particular a row outside the support can never be selected.

Keep the total fixed. Among the proper nonempty prescriptions, keep the sum in a cylinder fixed as long as it has more than the following number of unfrozen entries.

| Positions left | Release threshold |
|---|---|
| $l=1$ | $d$ |
| $2≤l<d$ | $r^{l-1}+1$ |

Single words need only the box constraint. For $d≤1$ there are no other constraints.

**There is always a move.** Let $f$ count the entries strictly between zero and one. If positive, $f≥2$ since the sum is an integer. While $f≤d+1$ every retained equation is either the total on these entries or redundant with it. For $f≥d+2$, write $A$ for the number of retained one-dimensional lines and $H_l$ for the retained cylinders of dimension $l≥2$. Count incidences with the unfrozen entries. Each entry is on $d$ lines and belongs to $\binom dl≤d^l$ cylinders of dimension $l$. Thus

$$(d+1)A≤fd,\qquad r^{l-1}H_l≤fd^l,\qquad
\sum_{l=2}^{d-1} H_l≤fd^3/r<f/((d+1)(d+2)).$$

Consequently $1+A+\sum H_l<f$. The retained homogeneous equations have a nonzero common direction on the unfrozen entries. Move along it up to the first boundary of the box. This fixes at least one more entry. No released constraint becomes active again. Finitely many moves yield a zero-one vector with the required sum.

**The rounding error fits.** When a cylinder is released with some positive fractional mass, it contains at most $r^l-1$ frozen ones. Otherwise it already satisfies its bound forever. In dimension one the final count is at most $r+d-1$. For $l≥2$ it is at most $r^l+r^{l-1}$. For every $1≤j<d$ both bounds imply

$$\#\text{selected in cylinder}≤r^l+jr^{l-1}≤\frac{r^d}{(r-1)^j}.$$

The last inequality follows from $(r+j)(r-1)^j≤r^{j+1}$ by induction. The full and empty prescriptions are immediate.

For the [standard games][game], $k=8w\lceil\log_2w\rceil$, $n=k+1$, $N=1+(w+1)n$, $M=2^k$ and $L=320nw^2\lceil\log_2w\rceil$. For $w≥4$ we have $k≥64$, $d+2≤N+2≤k^2$ and $k^{10}<2^k≤r$. These give the required margins even before the [upstream admissibility cutoff][admissible].

## Why this still proves the two lower bounds

For a fixed incoming family, every positive [shift test][shift] still has witnesses if one uses the relaxed uniform cap. This holds for each shift separately. Enlarging the incoming row set also preserves those witnesses. Iterating from all rows therefore retains at least the rows from the weighted run. Equality of the two histories is unnecessary. The [column filter][induction] is independent of the retained rows.

One estimate needs attention. [The transfer from labels to requests][answers] applies to any cap $\delta$. Substituting $\delta=1/(r-1)$ directly into the [generic sparsity hypothesis][moment] fails by a factor $r/(r-1)$. Instead use the preceding second-moment calculation. With $q=2w$ and the original $L/(8nw)$ colors, the colored answer alphabet has size $r/q$. The second moment is bounded by

$$\left(1+\frac{r}{q(r-1)}\right)^q<\exp(1),$$

because $r-1≥2q$ gives $r/(q(r-1))≤1/q+1/(2q^2)<\exp(1/q)-1$. The remaining coloring and density arguments in [Lemma 4.4][paper-moment] and [the extension step][extend] go through with the same $\theta$. This recovers [forgetting][forget], including its application to any extra rows the relaxed test retained. It leaves the loss budget, threshold for the number of values, and the [final contradiction][final] unchanged.

There is also a way to use [the generic Lean lemma][moment] unchanged for $w≥160$. Use $h-1$ colors where $h=L/(8nw)$. Its sparsity test becomes $4nwM(h-1)≤r-1$, immediate since $4nwMh=r$. The [admissibility bound][game] gives $h≥(11/4)w\ln(4NL+4)$. Since $\mathrm e<2.72$ and $\ln(4NL+4)>1$, even $h-1$ exceeds $\mathrm e w\ln(4NL+4)$. The missed-column probability is therefore still below $\theta$. This second argument only changes the auxiliary coloring.

This argument applies to the standard games used for Theorems 1.1 and 1.2. The general admissible-game hypothesis alone was not used to infer the rounding margins.

## Why a much smaller relaxation can still fail

Three free positions are necessary for this obstruction. With no free positions the single word suffices, and with one we can take any $r$ labels of positive weight. With two positions view each supported word as an edge of a bipartite graph. Multiply the probabilities by $r^2$. Each edge then carries at most one unit, and each vertex handles at most $r$. Join a source to every left vertex and every right vertex to a sink with capacity $r$. This gives a fractional flow of value $r^2$. Starting at zero, augment by one along residual paths until reaching that value. If stuck earlier, the reachable vertices would define a cut of capacity below $r^2$, contradicting the fractional flow. The resulting $r^2$ distinct edges give the exact uniform witness with the same fixed labels.

Assume $8\mid r$, $r≥8$, as in the standard games. Put $p=r/4$, which is even. Start with three positions. Use $r$ low labels and $p$ disjoint blocks of three high labels, all within the alphabet of $2r$ labels. For each pair $i,j$ modulo $p$, use high blocks $i,j,i+j$ in the three positions. Any two block indices determine the third.

In each of the $p^2$ block triples put the following seven special rows, using local high-label indices. Give each weight $1/2$.

~~~text
000 — 100 — 110 — 210 — 211 — 011 — 001 — back to 000
~~~

Consecutive rows differ in one coordinate. For every edge include $r-1$ ordinary rows of weight one, replacing its varying coordinate by each of the first $r-1$ low labels. Each such line has exactly two specials and its own $r-1$ ordinary rows. Its two fixed high labels identify its block triple and its edge.

Start the background with all $r^3$ low triples and remove $H=7p^2(r-1/2)$ of them. Order the triples by $(a,b,t)$, taking $(t,t+a,t+b)$ modulo $r$ for each index triple, and remove the first $H$. This is possible since $3p^2r≤H≤r^3$. The remaining ordinary background, the edge rows and the special rows have total weight $r^3$.

* A low label at any position loses at least $3p^2$ background rows, since each complete block of $r$ removals uses it once. It gains at most that many edge rows since at most three edges vary that coordinate per cycle.
* A high label belongs to $p$ block triples. Within each it is on at most three edges as a fixed label and appears in at most four specials. Its weight is at most $p(3(r-1)+2)≤r^2$.
* Two low labels pick out at most $r$ background rows. A low and a high label have at most $3p≤r$ edge completions. Two high labels determine one block triple. On an edge their weight is $r$, and off an edge only special rows can contribute, of total weight at most $7/2$.
* No individual triple has weight over one.

For $d≥3$ take the product with every low suffix of length $d-3$. Normalizing gives a weighted law with denominator $r$. There are $J=p^2r^{d-3}=r^{d-1}/16$ cycles, and the support size is $r^d+7J/2$.

Suppose a uniform subset of size $S$ passes with $s=r-1/(40d)$. A full prescription forces $S≥s^d≥r^d-r^{d-1}/40$. Each line, including the prescribed suffix, contains at most $S/s^{d-1}<r+1$ selected words, since $S≤r^d+7r^{d-1}/32$ and $s^{d-1}≥r^{d-1}-r^{d-2}/40$. Hence each selected adjacent pair of specials requires a separate deletion of an ordinary edge row.

Keeping $b$ specials on a seven-cycle produces at least $b-3$ selected edges. Indeed one can remove one endpoint per selected edge and the remaining independent set has size at most three. Summing the deletion cost over all cycles gives

$$S≤(r^d-7J/2)+3J=r^d-r^{d-1}/32,$$

contradicting the full prescription. This proof allows arbitrary subset sizes and does not assume the original weights after selection.

### At a legal first leaf

Take a [standard admissible game][admissible] with $w≥160$. From the full row space, choose $w$ control vertices including the root. Require copy zero at all controls and positive potential at the root. On the $d=N-w$ other vertices require membership in the support just constructed. Give rows meeting all these requirements score one and the rest zero. Give a column the value of bit $k$ of start word zero. This is a [valid leaf][leaf]. The [encoded row word][weights] at that copy is $2M-p_o$ when the true root copy is zero, so a score-one row has the bit set. A column opposite such a row has the bit clear.

At score one, every control has at most $M<s$ possible labels. Consequently all $w$ controls must be fixed by either test, using the entire budget. A uniform subset fails already on the unshifted test, even at denominator $s$. In contrast, take a score-one row with root potential at least two and all other control potentials positive. For each requested subset of controls subtract one from those potentials. Their new labels and the unchanged law on the other vertices give a weighted witness. This is a local deletion disagreement. It is not a complete short refutation or a counterexample to either separation.

## Reproduction and scope

Run `sh replay.sh` here with Lean 4.34.1 and Python 3.10 or newer. The [runner](replay.sh) compares [17 dependency reports](expected.log) and the [finite computations](check.log).

* [Round.lean](Round.lean) proves the tier counts from the incidence inequalities, the strict dimension margin, the integer error and denominator bounds, and the rational guard for the exponential estimate.
* [Parameter.lean](Parameter.lean) checks the standard parameter margins. [Odd.lean](Odd.lean) verifies the cycle inequality, summation, power estimate, line cap and contradiction from the stated counting hypotheses.
* [check.py](check.py) enumerates the supports at five alphabet sizes, checks every positive cylinder, tests a particular rounding and checks the two power inequalities at five dimensions.

The correspondence to the upstream definitions, the linear-algebra move, the incidence and packing constructions, and the real-valued second moment are written arguments. The Lean checks use Std and do not rebuild the upstream theorem.

[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L9-L17
[spread]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L14-L22
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/intro.tex#L12-L30
[cp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L14-L24
[circuits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L50-L55
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L75-L79
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L78-L83
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/RealCircuits.lean#L42-L56
[game]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L139-L153
[admissible]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L48-L66
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L31-L34
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L70-L91
[answers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L110-L130
[moment]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadLemma.lean#L69-L85
[paper-moment]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L45-L55
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L139-L187
[forget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L45-L65
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L105-L123
[leaf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L118-L131
[weights]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L80-L106
