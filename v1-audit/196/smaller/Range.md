# Note 196 · How many factors does the last step need?

**At least seven.** Even with full support and a collision score strictly below two at $t=\lfloor n/3\rfloor$, six independent steps can leave a pointwise error of order $1/\sqrt n$. The [formal transition][transition] needs $O(1/n)$. The [proof][proof] uses $4\cdot2^{40}$ factors, so this example does not defeat it. Seven is exact for the family below. The optimum for general measures remains undetermined here.

## A test at a third of the points

Write $U$ for the uniform law on $S_n$, $U_H$ for the uniform law on a subgroup, and $R_t$ for its number of orbits on ordered distinct $t$-tuples. For $0\le q\le1$ put $\mu_q=(1-q)U+qU_H$. Then

$$
a_t(\mu_q)=1+q^2(R_t-1),\qquad
\mu_q^{*r}=(1-q^r)U+q^r U_H\quad(r\ge1).
$$

Indeed each tuple in an orbit of size $b$ is sent uniformly to that orbit by $U_H$. Summing the squared probabilities over all inputs in that orbit gives one, as in [Lean’s orbit count][orbits]. Subtracting the uniform matrix leaves a matrix orthogonal to it because every row then sums to zero. This gives the first identity. The second follows because $U$ absorbs every law under convolution and $U_H$ is idempotent.

Let $H$ preserve a specified subset of size $\lfloor n/2\rfloor$, allowing all permutations within each part. For $n\ge3$ its mean sign is zero. Its index is $I=\binom n{\lfloor n/2\rfloor}$. All $2^t$ side patterns are possible and they determine exactly the orbits. The [maximum signed error][definitions] after $r$ factors is $q^r(I-1)$, attained at the identity.

Take $n=6m$, $t=2m$ and $q=2^{-m}$. Every permutation has positive mass and $a_t=2-2^{-2m}$. The six-factor error satisfies

$$
E_6=\frac{\binom{6m}{3m}-1}{2^{6m}}
\ge \frac{1}{2\sqrt{3m}}-2^{-6m}.
$$

For $j\ge1$, $\binom{2j}j/4^j$ lies between $1/(2\sqrt j)$ and $1/\sqrt{j+1}$. Both bounds hold at $j=1$ and its successive ratio $(2j+1)/(2j+2)$ lies between $\sqrt{j/(j+1)}$ and $\sqrt{(j+1)/(j+2)}$. Thus $nE_6$ is unbounded. These inputs even meet the [original threshold][threshold] eventually since $t\log t/\log^2 n$ tends to infinity. The obstruction concerns the last stage where the proof may use arbitrary measures mixing a third of the points.

### Seven suffice in this family, even when the subsets change

Allow a different subset and a different $q_i$ at each step. A product of at least seven factors equals $U$ with weight $1-\prod_i q_i$, plus the convolution of the subgroup laws with the remaining weight. The latter has mean sign zero and maximum mass at most $I/n!$, since convolution averages translates. Thus its contribution to the signed error is at most $(I-1)\prod_i q_i$. This bound is attained when all the subsets agree.

For $n\ge6$, mixing requires $q_i\le(2^t-1)^{-1/2}$. With $I\le2^{n-1}$, $n\le3t+2\le4t$ and $t\ge2$, the error $E$ obeys

$$
n E\le n 2^{n-1}(2^t-1)^{-7/2}
\le 8(4/3)^{7/2} t 2^{-t/2}<24.
$$

The last factor $t 2^{-t/2}$ is largest at integer $t=3$ by consecutive ratios. For $3\le n\le5$, $n(I-1)\le45$. The two smallest positive degrees have signed errors one and zero respectively. Hence $C=45$ suffices for this family at seven factors. It is necessary even with arbitrarily many factors at $n=5$, taking $q=1$ and always the same subset.

## Can the logarithmic threshold be vacuous?

[Problem 3.1][problem] asks about replacing the [threshold in Theorem 1.4][whole] by $C'\log n\le t\le n$. The [formal question][question] says $2\le t$ and omits an explicit $t\le n$. Neither difference breaks the conditional implication.

* The formal constants are real. If $C\le0$, the empty list qualifies at $n=3$ and any sufficiently large $t$. Its product is the identity point mass, with signed error four at the identity. Thus $C>0$ is forced.
* For $t\ge2$ the length multiplier is positive, including $n=0,1$ where Lean uses $\log 0=0$ and $0^0=1$. Consequently at least one factor is required. Its [mixing hypothesis][definitions] includes $t\le n$, excluding both tiny degrees and all oversized tuples.
* For $n\ge2$ one may increase $C'$ to at least three, forcing $t\ge2$ in the paper too. The expressions containing $1/\log t$ are then defined. Any fixed finite range $n\ge2$ can instead be covered by increasing $C$, since the error never exceeds $n!+2$. Larger $C$ also restricts the lists under consideration. These changes preserve existence of constants, without assigning a meaning to an undefined logarithmic ratio in the prose.
* For every fixed $C'$ and all sufficiently large $n$, $t=\lceil\max(1,C')\log n\rceil$ satisfies $2\le t\le n-2$. The [initial walk][walk] supplies a measure for that $t$. The [diameter deduction][deduction] only needs repeated copies of this one law. The initial length is $n^{4t+4}$ and the [extra factor][power] is at most $n^{31\log\log n}$ eventually, giving $\exp(O(\log^2 n))$. The [finite group bound][finite] handles the rest.

### How the affine example constrains both constants

At $n=2^d$, $d\ge4$, take $H=\mathrm{AGL}(d,2)$. The [paper][affine] and [Lean][example] give $R_3=1$, $R_4=2$, $R_5=6$. Three distinct points have no nontrivial affine relation. Among five, two different four-point relations would force repeated points. Every specified relation is realized by a plane and one outside point, and an independent five-tuple exists. Equality of affine relations identifies the orbit by extending a basis of the span of the differences.

Nonzero translations and elementary shears act by $2^{d-1}$ and $2^{d-2}$ transpositions respectively, and these generate the group. Thus all elements are even. The exact signed error of $U_H$ at every positive length is $I-2$, where

$$
I=\frac{n!}{n\prod_{j=0}^{d-1}(n-2^j)}.
$$

Indeed the error is $I-2$ on $H$, two on even permutations outside $H$ and zero on odd ones. The index is at least six because the alternating group is transitive on five-tuples and $H$ has six orbits. Consequently **every** $n=2^d$ with $C'\log n\le4$ forces $C\ge n(I-2)$, since one may take arbitrarily many factors. For $C'=1$ the input $n=32$ forces $C\ge 26{,}314{,}767{,}838{,}511{,}017{,}721{,}855{,}999{,}936$. This is the constant in the mixing question, separate from the word-length constant.

In particular $C'\le0$ is impossible. As $C'\downarrow0$, choosing the largest power of two at most $\exp(4/C')$ gives $\log C=\Omega(\exp(4/C')/C')$ by $n!\ge(n/2)^{n/2}$ and $|H|\le n^{1+\log_2 n}$. Even requiring full support and a strict score below two at $t=4$ would give the same necessary bound by taking $q\uparrow1$ at a fixed qualifying positive length. The error then tends to $I-2$. No fixed positive $C'$ is ruled out by this finite range alone.

## Reproduction

Run `python3 -I -B range.py` and compare [range.log](range.log). The [script](range.py) counts fixed tuples over every affine permutation on 16 points, computes actual tuple matrices and convolutions on six points for fixed and changing splits, checks the seven-factor bound through degree 1,000 and tests the six-factor lower bound through $m=4096$ at selected sizes. The general arguments above are written proofs. They do not settle Problem 3.1 or reduce the universal factor count in the formal proof.

[transition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L85-L95
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/WholeGroup.lean#L96-L133
[orbits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Subgroups.lean#L32-L41
[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L46-L73
[threshold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L39-L49
[problem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/limits.tex#L7-L13
[whole]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L54-L63
[question]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L126-L137
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L48-L59
[deduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L123-L137
[power]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L34-L60
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L76-L91
[affine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L82-L90
[example]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/AffineGroup.lean#L121-L165
