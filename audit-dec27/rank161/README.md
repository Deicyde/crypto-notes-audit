# Note 161 · A one-degree difference and the rank of the printed map

**Theorem 1.3 survives.** Lean asks for a strictly stronger property than [Definition 7.2(b)][paper] at the same parameter, even with $\rho=0$. The difference already appears on the very monomial in the paper’s test. Increasing the paper’s parameter by one always suffices to recover the Lean property. The actual decoder proves the stronger result directly.

The [previous rank argument][prior] also survives. It rules out keeping the full span of the formal map at the paper’s target. We identify the paper’s map inside a formal map by deleting outputs, compute its exact rank, and show which part of the guarantee deletion sacrifices.

## What one degree changes

Write $P_g$ for the printed $(g,0)$-exposing property and $L_g$ for [ExposingFraction g][formal]. Both allow a visible part depending on $y,w+B(x,y)$ and a residual polynomial in $y$ whose coefficients can depend on $x,w$. The paper tests on the space of all triples. Lean allows substitutions on arbitrary domains. Each implication below uses the canonical domain for necessity and pulls identities back for sufficiency.

* $P_g$ tests $x^Ty^S$ when $s=|S|\ge g|T|$. The residual degree may reach $\lfloor (1-1/g)s\rfloor$.
* $L_g$ takes any $d\ge gt$, tests [all products of polynomials][polys] of degrees at most $t,d$, and bounds the residual degree by $\max(0,d-\lfloor d/g\rfloor-1)$. At positive multiples of $g\ge2$ this is one less than the printed allowance at $s=d$.

In fact $L_g\Rightarrow P_g\Rightarrow L_{g+1}$ for every positive $g$. For the first implication set $t=|T|,d=s$. For the second, fix $d\ge(g+1)t$ and put $q=\lfloor d/(g+1)\rfloor$. Test a monomial with $|T|\le t$ and $s\le d$. If its $y$-degree is within the Lean allowance, put it entirely in the residual. Otherwise $d>0$ and

$$
s\ge d-q\ge gq\ge g|T|,\qquad (1-1/g)s\le d-d/g<d-q.
$$

The paper applies and its integer error degree is at most $d-q-1$. The monomials span the required spaces.

**The extra unit is necessary in general.** For each $g\ge2$ take one bit $x$, exactly $g$ bits of $y$, and one output $B=xy_1$. With $u=\prod_{j=2}^g y_j$, the only required target involving $x$ under $P_g$ is

$$
xy_1u=(w+B)u+wu.
$$

The residual has degree $g-1$. Test this same target under $L_g$ at $t=1,d=g$. Set $y_1=1$ and $w=x$. For $x=0,1$ the visible inputs coincide, since $w+B=0$. Adding the two claimed decompositions would write $u$ as a sum of two polynomials of degree at most $g-2$ in the remaining $g-1$ bits. Summing over that cube gives $1=0$. Every lower-degree monomial misses a bit, whereas $u$ is one exactly once. This separates the definitions without relying on any extra lower-degree test in Lean.

## Why the proof of the main theorem works

[The paper’s decoder][paperdecoder] already saves at least $\lfloor d/(32\gamma)\rfloor+1$ degrees on a monomial of degree $d$ in its nontrivial case. [Lean’s decoder][decoder] accepts arbitrary polynomial factors of degree at most $\gamma$. With $\mu=\lfloor d/\gamma\rfloor$ it groups these factors, saves $\lfloor\mu/32\rfloor+1$ and restores the remainder of degree $d\bmod\gamma$. When $t=0$ the whole expression is visible. Thus the [actual call][fraction] proves $L_{32\gamma}$ directly from Definition 7.2(a). The separating map above was only assumed to satisfy $P_g$.

[The referee][ref] uses two such calls at $\gamma=t$, where here $t$ denotes the [auxiliary root][root] with $t^8\le u\le t^{16}$. For $n\le u^A$ the lengths supplied to the [fixed-exponent lemma][fixed] are $nt^5,nt^7\le t^{16A+7}$. Both output counts therefore fit $nu$. The [division argument][division] gets the stronger property it requests. [Digest construction][digest], [normal form][normal] and the [main proof][main] use fixed exponents. The [numbered conclusion][statement] agrees with the [paper][theorem] and requires the sum bound simultaneously for all large lengths, block counts above the threshold and functions of the prescribed depth. It needs neither the sharper output count below nor an identification of $P_g$ with $L_g$.

## Which outputs are actually needed to preserve the span?

Use the paper’s [parameters][lengths] $M=2^b$, $N=2^{b'}\ge M$, in $q$ variables. The first input box has width $A$ in each coordinate, and the second has the other width. Either order of $M,N$ works. A mask $c\in[0,M)^q$ records the derivative choices, one bit per digit and variable. Let $H$ be any set of masks closed under clearing bits. This includes the [paper’s list][map], where each digit selects at most $h_0=64(b'+1)$ variables.

The exact rank of all the output bilinear forms, over the two-element field, is

$$
\boxed{\displaystyle R(H)=\sum_{c\in H}\prod_{i=1}^q (M+N-1-2c_i).}
$$

**Why this is the same family of coordinates.** In the [formal map][leanmap] use the larger box on both sides, with the natural inclusion for the smaller input. Take $\kappa=q+1$. The [sufficient degree condition][criterion] reduces to $1<\gamma$, and every derivative mask is available. Select the masks in $H$, put zero on the extra high digits, and keep exponents below $M+N$ in each variable. For the printed choice of $H$ this gives the printed map, ignoring optional zero padding. It is a projection of the general construction. The [separate fixed-$A$ instantiation][fixed] uses different parameters.

Indeed the [section operation][sections] separates low bits, acts on the quotients and reinserts the low bits. An [ordinary derivative][deriv] kills even exponents and lowers odd ones by one. By [digit recursion][digits] the mask $c$ kills exponent $a$ unless all set bits of $c$ occur in $a$. If they do, the resulting exponent is $a-c$. Zero extra digits therefore have no effect.

**Rank proof.** Group columns $x_a y_v$ by $s=a+v$. A row for mask $c$ and coefficient $e$ has entries only in the group $s=e+c$. There its value on a column is the indicator that $c$ is contained bitwise in $a$. Missing rows with a negative $s_i-c_i$ may be treated as zero. Different groups use disjoint columns.

In one coordinate at sum $s$, the allowed first exponents form an interval of length

$$
d(s)=\min(M,s+1,M+N-1-s),\qquad 0\le s<M+N-1.
$$

For $s<M$ this is a prefix from zero. For $M\le s<N$ it consists of $M$ consecutive integers, so the low $b$ bits take every value once. For $s\ge N$ it is a suffix ending at $A-1$. Label the suffix by $z=A-1-a$. The low $b$ bits of $z$ are the complements of those of $a$, since $M$ divides $A$.

In all coordinates together the columns thus have labels in $D_s=\prod_i[0,d(s_i))$, a set closed under clearing bits. Without reflections the rows are the squarefree monomials indexed by $H$ evaluated on those labels. All rows outside $H\cap D_s$ vanish, and on rows and columns in the intersection the inclusion matrix is triangular with unit diagonal. Reflecting a bit in a monomial adds the monomial obtained by deleting that bit if present. This is an invertible row operation on **both** downward-closed families $H$ and $H\cap D_s$. So the original rows indexed by the intersection still form a basis. Each has a legal coefficient $e=s-c$.

A mask $c$ survives in the basis for exactly the sums with $c_i\le s_i<M+N-1-c_i$ in every coordinate. Counting these sums proves the formula. Keeping just this basis preserves any exposing property of the list. If $B=C B_0$ reconstructs the old outputs from the kept ones, substitute $w=Cw_0$ in the old decomposition. Its visible and residual functions then use only the allowed new arguments.

## What the rank obstruction does and does not say

For all masks $R(H)=(MN)^q$. For the printed choice, $\sum_i c_i\le h_0(M-1)$ for every mask. Dividing the formula by the **unpadded** list size $|H|(M+N)^q$ and using $\prod_i(1-u_i)\ge 1-\sum_i u_i$ gives a ratio at least

$$
1-\frac{q+2h_0(M-1)}{M+N}=1-o(1).
$$

Here $N\ge qM$ and $h_0=o(q)$. Almost all the printed coefficient count is necessary to preserve its span. Yet its rank is strictly below $(MN)^q$ eventually, since $h_0<q$ omits masks with positive contributions. This is consistent with the [earlier full-span obstruction][prior].

There is an exact interpretation of the lost rank. A bilinear map is **1-exposing if and only if its output span contains every coordinate product**. Sufficiency follows by applying the same linear combination to the masked outputs and to the masks. For necessity fix a target $p=x_i y_j$ and write its decomposition as $p=V(y,w+B)+E(x,w)$. Setting $x=0$ and $y=0$ separately shows $V(y,w)=E(x,w)=F(w)$ for a single function $F$. Thus $F(w+B)=F(w)+p$. Along any list of input pairs whose outputs sum to zero, this telescopes to zero for the target sum too. Applied to pairs of unit vectors, every column dependence annihilates every coordinate. This forces full rank. Consequently the printed projection eventually loses 1-exposure, while its [own proof][printed] gives the required $\gamma$-exposure. The full map’s guarantee alone would not justify deletion.

## Replay and limits

Run **sh replay.sh** with Lean 4.34.1 via Elan and Python 3. [Boundary.lean](Boundary.lean) checks the parameter shift and the cube contradiction using a transcription of [shrink][formal] under the [CC0 option][license]. [Fibres.lean](Fibres.lean) checks the scalar digit recursion, interval bounds, reflected incidence kernels, invertible minor and masked-dependence argument. The [23 strict reports](expected.log) match [the replay](verified.log). [check.py](check.py) builds the coefficient rows directly and verifies rank and basis selection for [739 small families](expected-python.log). These are tests of the formula, not instances of the paper’s asymptotic parameter choice.

The scalar recursion and masked decomposition are standalone Std models. Identifying them with the source definitions, assembling the multivariate rank and dimension argument, and tracing the proof to Theorem 1.3 are written checks. This replay does not rebuild the upstream development.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L28-L38
[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/52168d722715c1c0c1d8cf144c3d9eb28fca6342/v1-audit/161/Derivatives.md#L1-L36
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Exposing.lean#L83-L100
[polys]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Knowledge.lean#L54-L96
[paperdecoder]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L109-L114
[decoder]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Fraction.lean#L36-L67
[fraction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Fraction.lean#L70-L93
[ref]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee.lean#L23-L57
[root]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Tools/Counting.lean#L67-L71
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/ShortMaps.lean#L101-L137
[division]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Division.lean#L126-L134
[digest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Digest.lean#L45-L58
[normal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/NormalForm.lean#L79-L94
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Main.lean#L37-L73
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Statements.lean#L19-L23
[lengths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L42-L53
[map]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L58-L62
[leanmap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/ShortMaps.lean#L35-L47
[criterion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/ShortMaps.lean#L53-L59
[sections]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Sections.lean#L80-L130
[deriv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Derivatives.lean#L20-L30
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Digits.lean#L19-L23
[printed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L64-L87
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/intro.tex#L25-L29
[license]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/README.md#L5
