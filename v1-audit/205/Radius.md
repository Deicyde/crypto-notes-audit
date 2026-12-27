# Note 205 · How far can the three-query fixed-vector proof go?

**The proof’s vector equation requires a success guarantee of at least three quarters to meet its radius bound with the stated scaling.** At that endpoint, every solution in the required ball lies on its boundary at every position. At success two thirds, the smallest possible radius, over all normalized three-query trees, is between **0.7424617106 and 0.7424617107**. An adaptive corrector for a two-word code attains it. With queries fixed before seeing the answers, the smallest radius at two thirds is exactly one.

[Theorem 1.2][main] survives. The [earlier check](Note205.md) addressed the empty code in finding 3 and the sufficiency of the endpoint estimate. Here we test necessity on actual correction trees, including signed solutions. The [paper][scalar] proves that a scalar sufficient condition fails beyond error $1/4$. A priori the vector equation might still have a small solution there. The argument below rules this out. It leaves the [open question][open] about code size at lower success rates unresolved.

## The precise step under test

Fix a codeword with indicator vector $F$, one unit entry at each position. Use the [paper's trilinear map][map] $T$ of a randomized decision tree, padded to three reads. Each leaf contributes the product of the three coordinates selected by its query and answer path, to the symbol it returns. Write $T(Y)$ for $T(Y,Y,Y)$. The size of $Y$ is the largest row sum of absolute values.

With error parameter $e$, the [paper][fixed] and [Lean argument][odd] take $\lambda=1/(1-e)$ and seek $Z$ such that $F-Z=\lambda(T(F)-T(Z))$. The [next lemma][next] asks for size at most $1/2$. Set $W=-Z$. Since the degree is odd, the equation becomes

$$
 (1-e)W=T(F)-(1-e)F+T(W).
$$

The first two terms on the right sum to $e$ on each row, because every decision tree outputs a symbol. This holds even when the actual success probability exceeds the promised one.

## Where Lean’s abstraction changes the answer

The [comment above the defect lemma][defect] says the difference has size $\lambda e$. Read literally as an equality, this is false for its stated domain. The [definition of SizeLE][size] and the formal lemma unambiguously give an **upper bound**. The [abstract structure][abstract] requires at most unit mass on normalized inputs. The [actual tree construction][build] has total mass one on every codeword, because [padding probabilities][padding] sum to one and [each tree outputs a symbol][ind].

Here is a concrete abstract counterexample. Use two binary positions, smoothness parameter $1/2$, and the nonempty singleton code $\{00\}$. For both targets put weight $1-e$ on the single path reading position zero and answer zero in all three slots, with output zero. Put all other weights at zero.

* Every weighted absolute product sum is at most the product of the three input sizes, since the weight is at most one and each entry is bounded by its row size. The concentrated-input bound has exactly the same right side since $(1/2)\cdot2=1$.
* The clean word gives $T(F)=(1-e)F$, meeting the abstract success condition at equality. At $e=1/4$ the actual defect is zero, whereas $\lambda e=1/3$.
* Even at $e=1/3$, $Z=0$ solves the matching-error equation, since $T(0)=0$ and $\lambda T(F)=F$. Here $T(F)$ has mass $2/3$ per row. This is impossible for a normalized padded tree. A missing third of probability cannot simply disappear.

The wording can be repaired by adding “at most”. For the paper's trees the literal equality follows because $T(F)-(1-e)F$ is entrywise nonnegative with row mass $e$. The argument below uses normalized trees throughout.

## A bound that allows adaptive choices and signed entries

Suppose $W$ has size at most $r$, and let $m$ be its least signed row sum. Thus $-r\le m\le r$. For any tree with $d$ reads left, the total signed mass after summing over output symbols lies between

$$
 L_d=2\left(\frac{r+m}{2}\right)^d-r^d
 \quad\text{and}\quad H_d=r^d.
$$

A leaf has mass one. At a query, write $s$ for the signed sum of the queried row and $b$ for its absolute sum. The positive entries total $(b+s)/2$, and the magnitudes of negative entries total $(b-s)/2$. Each answer can lead to a different child. Bounding its mass below by $L_d$ on positive entries and above by $H_d$ on negative ones gives

$$
 \frac{s(L_d+H_d)+b(L_d-H_d)}2
 \ge \frac{m(L_d+H_d)+r(L_d-H_d)}2=L_{d+1}.
$$

The signs follow from $-H_d\le L_d\le H_d$. The upper bound follows by absolute values. Random mixtures preserve both bounds. This also covers repeated queries and any arrangement of dummy queries.

At a position attaining $m$, summing the equation therefore gives

$$
 0\ge e+2((r+m)/2)^3-r^3-(1-e)m.
$$

For $r=1/2$, the right side is

$$
 (1+m)(e-1/4)+(1/2-m)^2(5/2+m)/4.
$$

Thus $e\ge1/4$ forces $e=1/4$ and $m=1/2$. Every row of $W$ must be nonnegative and have sum exactly $1/2$, so every row of $Z$ is nonpositive. No cancellation can improve the radius.

## The exact minimum beyond the endpoint

For $1/4\le e\le1/3$, put $a=\sqrt{(1-e)/3}$. Define $R$ as the unique root on $[a,1]$ of

$$
 g(r)=e+(1-e)r-r^3-4a^3.
$$

Indeed $g(a)=e-2a^3\ge0$, $g(1)=-4a^3<0$, and $g$ decreases strictly to the right of $a$. Taking $u=(r+m)/2$, the right side of the preceding tree inequality equals $g(r)+2(u-a)^2(u+2a)$. Thus $g(r)\le0$. If $e>1/4$, even a vector of size below $a$ would pass the test at radius $a$, which is impossible. Consequently its size is at least $R$. At $e=1/4$ the preceding endpoint proof gives $R=1/2$.

**Nonadaptive trees have a stricter obstruction when $e>1/4$.** If the three positions are chosen in advance, each tree's total is the product of the three signed row sums, independent of its output rule. Work with $Z$ and suppose its size is $r<1$. If its largest signed row sum $M$ is positive, each product is at most $Mr^2$, so $(1-e)M\le-e+Mr^2$. This would imply $e\le M(r^2-1+e)<e$. If $M=0$, all products are nonpositive and the same inequality is impossible. Thus $W$ has positive row sums. Its least one must satisfy $(1-e)m\ge e+m^3$, impossible since $(1+m)(m^2-m+e)>0$. Size one always works by taking $Z=F$, which makes the resulting fixed vector zero.

## A genuine corrector attaining the adaptive minimum

For every even $n\ge16$, use the code $\{0^n,3^n\}$ over $\{0,1,2,3\}$. Split positions equally into blocks $L,H$. Write $\mathbf e_j$ for the unit vector at symbol $j$. Define

$$
 W_L=a\mathbf e_1-(R-a)\mathbf e_2,\qquad
 W_H=R\mathbf e_1,\qquad
 t=\frac{1-e}{R^2+Ra+a^2}.
$$

Use the indicated row throughout each block. Both absolute sums are $R$, and $0<t\le1$ since $R\ge a$ and $3a^2=1-e$.

* In mode A start in $L$. After any answer 2, switch to $H$ for all remaining queries. In mode B always use $H$. Each of the three reads is uniform in the current block with fresh randomness.
* For a target in $L$ use mode A. For a target in $H$ use mode B with probability $t$ and mode A otherwise.
* On three copies of the same clean symbol $c\in\{0,3\}$, return $c$ with probability $1-e$ and 1 otherwise. On exactly two copies of $c$, return $c$.
* For a target in $L$ when all replies are from $\{1,2\}$ and include a 2, return 2 with probability $t$ and 1 otherwise. In every remaining case return 1.

This corrects every received word with up to $n/16$ changes. Given the history, the next position is corrupted with probability at most $1/8$. Conditional on the time and history of the first corrupted read, the probability of a further corrupted read is at most $2/8$. A single corrupted read gives the correct majority. With no corrupted reads success is $1-e$, and conditional on any corrupted read it is at least $3/4\ge1-e$. The [smoothness test][smooth] counts nodes even off the path. Presample one position per block per depth, so a particular position occurs anywhere with probability at most $6/n$.

On either clean word the defect $T(F)-(1-e)F$ is $e\mathbf e_1$. On $W$ only replies 1 and 2 contribute. In mode A the all-ones path has mass $a^3$. Every other contributing path has exactly one 2, since all later queries read block $H$. Their total mass is $-(R^3-a^3)$, by expanding the three possible times of the switch. Thus mode A has signed sum $V=2a^3-R^3$ and mode B has sum $R^3$.

For $L$ the output at symbol 2 is $-t(R^3-a^3)=-(1-e)(R-a)$. The full sum after adding the defect is $e+V=(1-e)(2a-R)$ by the root equation. This gives the correct entry at 1 as well. For $H$ the only contributing output is 1, and $e+V+t(R^3-V)=(1-e)R$. This verifies every coordinate for both words.

The minimum is over normalized correctors and solutions with the indicated scaling. The example has two codewords and does not imply a size lower bound. The distinction between adaptive and nonadaptive trees here concerns the auxiliary equation.

## Reproduction and limits

[Defect.lean](Defect.lean) imports the pinned definition and constructs the one-path map at $e=1/4$. It checks the map's constraints, the correction condition, the zero defect and the strict positivity of the claimed size. For [its dependency log](Defect.log), set SOURCE_ROOT to the absolute path of the pinned source checkout and LEAN_PATH to the absolute library paths for Mathlib and its dependencies. Run the [replay script](defect.sh) with Bash. We ran the script, which rebuilt the imported module in a temporary directory.

[Barriers.lean](Barriers.lean) proves the signed-mass recurrence for arbitrary finite trees and mixtures, the endpoint and the cubic lower bound, including the obstruction at radius $37/50$ for success two thirds. Its inductive type records just the scalar masses. The identification with the source's path weights, the construction and the nonadaptive argument are written proofs. We did not rebuild the upstream project.

[The checker](adaptive.py) expands all answer paths symbolically. All 16 coordinate equations reduce to zero using the cubic. For length 32 it checks the two ends of the error interval on 56 block histograms representing 9,122 codeword and received-word pairs. It isolates the root at $e=1/3$ by rational sign comparisons. We used SymPy 1.14.0 and Lean 4.34.1 with Mathlib on the search path. Compare the [symbolic and finite output](adaptive.log) and [Lean dependencies](Barriers.log).

~~~sh
python3 -B adaptive.py | diff -u adaptive.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Barriers.lean | diff -u Barriers.log -
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/intro.tex#L13-L26
[scalar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/copies.tex#L98-L108
[open]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/limits.tex#L22-L27
[map]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/correctors.tex#L32-L47
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/correctors.tex#L69-L79
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Odd.lean#L81-L96
[next]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/correctors.tex#L51-L55
[defect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Multilinear.lean#L128-L149
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Multilinear.lean#L22-L26
[abstract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Multilinear.lean#L99-L110
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/TreeWeights.lean#L146-L173
[padding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/TreeWeights.lean#L29-L48
[ind]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/TreeWeights.lean#L86-L100
[smooth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/correctors.tex#L7-L11
