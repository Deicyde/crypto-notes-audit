# Note 205 · Same answers on every word, different vectors in the proof

**Two correctors can agree on every possible received word, for every target and even for each shared random choice, yet give different auxiliary vectors in Theorem 8.3.** The difference persists at arbitrarily large lengths. We give its exact maximum for every alphabet size. For a fixed tree distribution the small solution is unique, so a different choice of solution cannot remove this effect.

[Theorem 1.2 in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/intro.tex#L13-L26) and [its Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Statements.lean#L16-L21) bound how much information a code can store. Both survive. The proof can choose a tree representation. It never has to recover the auxiliary vector from the input-output behavior alone.

## The exact point under review

[Finding 109](../../v1-audit/205/Radius.md#where-leans-abstraction-changes-the-answer) distinguishes an upper bound for [abstract maps](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Multilinear.lean#L99-L112) from [equality on actual trees](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/correctors.tex#L34-L47). We tested whether the weaker formal hypothesis loses control of the chosen vector. Throughout, the error parameter is $1/4$ and the corrector has three queries.

For a clean codeword let $F$ be its indicator, one unit vector at each position. Write $T(Y)$ for the trilinear map with all three inputs $Y$. Its [leaf formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/TreeWeights.lean#L44-L58) multiplies three entries **even when a query repeats**. On a word the answer to a repeated query is always the same. On a table of probability rows the formula makes a fresh independent draw each time. These interpretations agree on [indicators of words](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/TreeWeights.lean#L86-L100).

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/correctors.tex#L69-L79) and [formal argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Odd.lean#L81-L96) choose $Z$ of size at most $1/2$ satisfying

$$Z=F-\tfrac43 T(F)+\tfrac43 T(Z).$$

Size is the largest row sum of absolute values. The downstream fixed vector is $F-Z$.

### Uniqueness even for the abstract maps

Iterate the right side from zero, giving $Z_j$. The [defect bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Multilinear.lean#L128-L149) gives the constant term size at most $1/3$. The [increment inequality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Majorant.lean#L20-L27) and [the cubic bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Majorant.lean#L67-L80) give, for **any** small solution,

$$r_0=0,\qquad r_{j+1}=1/3+4r_j^3/3,\qquad
\|Z_j\|\le r_j,\qquad \|Z-Z_j\|\le 1/2-r_j.$$

Indeed $1/2$ is fixed by the scalar recursion. Compare $Z_j$ with $Z$ at the two radii $r_j,1/2$ and apply the increment inequality. For $g_j=1-2r_j$ the update is $g\mapsto g-g^2+g^3/3$. On $[0,1]$ this lies between $g/(1+2g)$ and $g/(1+g)$ by multiplication. Thus

$$\frac{1}{1+2j}\le g_j\le\frac{1}{1+j}.$$

Every small solution is the same limit. Existence already follows from the [original compactness argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Majorant.lean#L82-L101). No mass equality is needed.

For actual trees every $-Z_j$ is nonnegative and increases coordinatewise. The constant term of its recursion is nonnegative by correctness, and all path weights are nonnegative. Every row has mass exactly $r_j$ by induction. A complete three-read tree evaluated on rows of common mass $r$ has output mass $r^3$, by summing from the leaves upward. The argument includes the [padding and averaging](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/TreeWeights.lean#L146-L173). Hence every row of $-Z$ has mass $1/2$ and every row error is exactly $g_j/2$. The rate from zero is of order $1/j$.

## How far can identical word behavior move the solution?

Let $m≥2$ be the alphabet size. For actual trees put $P=-2Z$ and $D=4T(F)-3F$. Both have probability rows. The fixed point equation becomes

$$3P=2D+T(P).$$

Fix the same clean word in both comparisons. Use $Q,T'$ for the second corrector and assume equal output distributions on all deterministic words at each target. In particular $D$ is common. Let $t$ be the largest total variation distance of corresponding rows of $P,Q$. This is exactly the size of $Z-Z'$. We claim the sharp bound

$$3t\le 1-\frac{(1-t)^3}{m^2}.$$

First $t≤1/3$ by the common $2D$ term. For each position $i$ set $H_i(a)=\min(P_i(a),Q_i(a))$. Its mass is at least $1-t$. Write $s_i=\sum_a H_i(a)^3$. Convexity gives $s_i≥(1-t)^3/m^2=:b>0$.

Make a random **consistent word** with independent positions of laws $R_i(a)=H_i(a)^3/s_i$. Fix a deterministic padded tree. On a path consistent with a word, suppose position $i$ occurs $k$ times with answer $a$. Its contribution to the fresh-answer path probability under $P$ is at least

$$H_i(a)^k=s_i^{k/3}R_i(a)^{k/3}\ge b^{k/3}R_i(a).$$

Multiply over the distinct positions. Their multiplicities sum to three, so the path probability is at least $b$ times its probability under the consistent word. Other paths have nonnegative mass. Sum over paths giving a particular output and average over trees. Apply the same argument to $Q$. Since the correctors agree on every word, their outputs on this random word have a common distribution. Thus $T(P)$ and $T'(Q)$ overlap by at least $b$ on every row. The fixed point equation gives the claim.

If each path queries distinct positions, independent rows give precisely the law obtained by sampling a word first. In that case the two fixed point equations agree on probability rows. Uniqueness forces $t=0$.

### Attainment for every alphabet

Take any positive length $n$ divisible by $m$ and split the positions into $m$ equal colors indexed modulo $m$. Use the code of all $m$ constant words. At target color $j$, sample one position uniformly from color $j$ with probability $3/4$ and uniformly from all positions otherwise. Let its color be $k$. Read this same position three times.

* On three identical answers $a$, both trees output $a+j-k$ modulo $m$.
* On any inconsistent answers, the first outputs $j$ and the second $j+1$ modulo $m$.

These differ only on paths impossible on a word. On a clean constant $c$ both output $c$ with probability $3/4+1/(4m)$, and $D$ is uniform. A position is sampled with probability at most $(3m+1)/(4n)$. The [smoothness condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Smooth.lean#L75-L84) holds with parameter $4/(3m+1)$. Corrupting a fraction $1/[m(3m+1)]$ loses at most $1/(4m)$ in success probability. These are genuine [locally correctable codes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Definitions.lean#L29-L36) even at lengths allowing many corruptions.

Let $w$ be the unique solution of $3w-w^3=2/m$ in $(0,1/m)$. The left side increases from zero to a value greater than $2/m$. Set $t=1-mw$. For positions of color $j$ take

$$P_j=w\mathbf 1+t\mathbf e_j,\qquad Q_j=w\mathbf 1+t\mathbf e_{j+1}.$$

Rotating from color $k$ to $j$ carries each exceptional symbol to its target counterpart. Conditional on any sampled color, every other output symbol has just one contributing answer triple, with all entries equal and mass $w^3$. Thus the required equation in that coordinate is exactly $3w=2/m+w^3$. The exceptional coordinate follows by total mass. These are the unique small solutions after rescaling. Their distance attains equality since $3t=1-mw^3$. The function $3t+(1-t)^3/m^2$ is strictly increasing on $[0,1]$, so this is the maximum.

## What if the trees themselves are close?

Suppose that at each target the two distributions of padded deterministic trees can be sampled together with probability of disagreement at most $d$. This includes labels on paths that no word visits. Now $D,D'$ can differ, with row distance at most $4d$. When the trees agree, couple the next two answers at each matching history so they agree with probability at least $1-t$. This works adaptively. The output overlap is at least $(1-d)(1-t)^3$. Therefore

$$3t\le 8d+1-(1-d)(1-t)^3,\qquad d\ge\frac{t^2}{3+t^2}.$$

The second inequality follows by cancelling $3-t>0$. It is sharp for every $0≤t≤1$, so the greatest possible distance for small $d$ is of order $\sqrt d$.

To see sharpness use the two constant words $0^n,3^n$ over four symbols. Read three independent uniform positions with replacement. For a parameter $d=t^2/(3+t^2)$, choose a seed $0,1,2$ with probabilities $3/4,1/4-d,d$.

* On three copies of a code symbol, return it for seed zero and the seed otherwise. On exactly two copies, return that symbol.
* On replies all in $\{1,2\}$, return 2 if any is 2 or the seed is 2. Otherwise return 1. All cases left over also return 1.

Compare to the tree at $d=0$ by changing seed 2 to seed 1. The whole trees differ with probability $d$. At clean-letter fraction $r$, success is $3r^3/4+3r^2(1-r)$, at least $3/4$ for $r≥15/16$. Each position appears with probability at most $3/n$. On both clean words the proposed probability rows are point mass at 1 for the first tree and $(1-t)\mathbf e_1+t\mathbf e_2$ for the second. For the latter, $D$ has mass $4d$ at 2 and the tree output has mass $1-(1-d)(1-t)^3$ there. The displayed inequality at equality is precisely the equation at 2. The remaining mass is at 1.

Both examples have finite support at each target. The first uses at most $n$ deterministic trees and the second at most $3n^3$. The [formal probability law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Definitions.lean#L5-L23) permits arbitrary real weights on that finite support.

## Why padding does not cause this effect

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/correctors.tex#L30-L32) repeats a single uniformly sampled position after early termination. The [formal definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/TreeWeights.lean#L29-L48) uses a fresh uniform position for each dummy query. All these replies are ignored. Once the real path ends, the sum over each dummy reply is a row sum. On $F$ and $Z$ these sums are constant across positions, respectively 1 and $-1/2$. Even in the [matrix applied to the fixed vector](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Odd.lean#L25-L39) each summand has at most one free slot. If that slot is a dummy, only its uniform marginal matters. Thus either padding choice works here. Our repeated-read example depends on the **output labels** assigned to inconsistent answers.

## Consequences for the proof

[Theorem 8.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/correctors.tex#L23-L32) starts with an actual smooth tree. The [formal reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/SmoothBound.lean#L80-L96) takes the map supplied by that tree. [Lemma 8.4](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/CodeBound.lean#L70-L101) needs one suitable fixed vector for each codeword. It uses closeness to the indicator to keep different codewords separated. There is no comparison between trees implementing the same correction rule. The [smoothing step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/Smooth.lean#L83-L113) and [final deduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Correctors/ThreeQueries.lean#L10-L13) have the same freedom. In the equal-color example every position is already below the pruning threshold. Leaving the trees unchanged is permitted. The existence proof need not select that particular pruning. Neither construction changes the bound on the number of codewords.

## Reproduction and scope

Use absolute paths, the [pinned source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) and Lean 4.34.1 with Python 3.10 or newer.

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build ThreeQueryLCC.Correctors.Majorant
lake env sh "$AUDIT/audit-dec27/stable205/replay.sh" "$SOURCE"
~~~

[Critical.lean](Critical.lean) checks existence, the iteration estimate and uniqueness on the original abstract maps. [Stability.lean](Stability.lean) checks the overlap inequality, cubic mass and path factors, comparison of roots, the sharp substitutions and success estimates. The [runner](replay.sh) compares [the axiom reports](expected.log) and two independent computations. [rotate.py](rotate.py) checks the [rotating example](rotate.log) through twelve symbols by exact reduction modulo the cubic, with separate checks on deterministic and corrupted words. [mix.py](mix.py) checks the [perturbed trees](mix.log) by rational path expansion and complete histograms through length 32.

The general tree arguments, including the passage from paths to output distributions, the interpretation of normalized iterates and the link to the final bounds, are written proofs. The finite computations test the constructions. This check does not rebuild the upstream code-size theorem.
