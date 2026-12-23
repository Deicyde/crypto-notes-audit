# Note 213 — a full product after any $q-1$ deletions

**Result.** Let $q=p^k$ with $p$ prime and $k\ge1$. Pool $2(q-1)$ generating sets of any finite abelian group $\Gamma$ whose exponent divides $q$. Delete any $q-1$ occurrences in total, or fewer. Among the survivors one can select exactly

$$
d(\Gamma)=\sum_i(q_i-1),\qquad \Gamma\cong\bigoplus_i\mathbb Z/q_i\mathbb Z
$$

occurrences whose product of differences $\prod_v(X^v-1)$ is nonzero in $\mathbb F_p[\Gamma]$. These occurrences alone have every group element as a subset sum. The guarantee is sharp for the number of arbitrary deletions. In $\mathbb Z/q\mathbb Z$ start with $2(q-1)$ copies of $1$ and remove $q$ copies. The remaining $q-2$ copies miss $-1$.

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L3-L7) and [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Statements.lean#L65-L70) guarantee coverage after one deletion. This is a separate mathematical strengthening. The proof below uses a sharper version of the paper’s [linear forms theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L3-L11). In particular three bases suffice over $\mathbb F_3$ in dimensions up to four, and [a further argument](Three.md) extends this to **dimension five**. The [question in arbitrary dimension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/open.tex#L9-L13) remains outside this argument.

## A criterion for linear forms

Put $m=q-1$. Let $V$ be the $n$-dimensional space of linear forms over any field $F$ of characteristic $p$. Take a finite family indexed by positions, counting repetitions. Assume that every subspace of codimension $r\ge1$ has at least $B_r$ occurrences outside it, where

$$
 B_1=m,\qquad B_r=(2r-1)m-\delta_r\quad(r\ge2),\qquad
 \delta_2=\lfloor q/2\rfloor,\quad \delta_r=\lceil q/2\rceil\quad(r\ge3).
$$

Then some $nm$ positions have product with nonzero coefficient of $x_1^m\cdots x_n^m$. The [upstream bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L7-L9) is $2rm-1$. Our argument first establishes the displayed bound in dimension two and uses that case for the extra unit when $q$ is odd and $r\ge3$.

Use the [truncated polynomial algebra](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L15-L19) $A(V)=F[x_1,\ldots,x_n]/(x_1^q,\ldots,x_n^q)$. Any basis can serve as variables by Frobenius. The highest degree in dimension $n$ is $nm$, with one basis monomial. Call a nonzero product of that degree **full**. A subproduct of a nonzero product is nonzero, so at most $dm$ of its factors belong to a $d$-dimensional subspace. Every nonzero homogeneous element below top degree can be multiplied nontrivially by some linear form. Indeed a monomial with nonzero coefficient can be completed to the top monomial by its complementary monomial, and no other monomial contributes there. The zero-dimensional case uses the empty product.

## Stop at the first gap

Use the [one-step rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/idea.tex#L67-L77) for forms. Let $L_j$ denote the positions at level $j$ and $H_j$ the span of levels strictly below $j$. Initially all positions lie at zero. Require the product of $L_{j+1}$ to survive in $A(V/H_j)$ for every $j\ge0$. A one-step move from $j$ need only check the receiving product, since all others lose a factor or pass to a smaller subspace of relations. Choose the **lowest source level** admitting a move. Stop when no move is possible or a move first empties a level with positions above it. Until a gap appears the occupied levels are consecutive from zero, so the sum of levels is bounded and strictly increases.

We use the [alternating-level argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/levels.tex#L30-L35) with [linear forms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L37-L44). In any legal state the combined product of $L_{j+1},L_{j+3},\ldots$ survives modulo $H_j$. Indeed the tail survives modulo $H_{j+2}$ by induction, hence modulo $H_j+\operatorname{span} L_{j+1}$. In coordinates separating the latter span in $V/H_j$, the tail has a nonzero term of degree zero in those variables. Multiplying by the nonzero first product preserves a nonzero component of that lowest degree shifted by $|L_{j+1}|$.

Suppose the first gap opens by sending the last occurrence $v$ from $t$ to $t+1$. Write $K=V/H_t$ and $r=\dim K$. The image of $v$ is nonzero since the receiving product survived. In $K$ the levels above the gap split as follows.

- **After** the move the product $P_0$ on $t+1,t+3,\ldots$ is nonzero and includes $v$.
- **Before** the move the product $G_0$ on $t+2,t+4,\ldots$ is nonzero modulo the old $H_{t+1}=H_t+\langle v\rangle$. These positions do not move, so $G_0$ survives in $A(K/\langle v\rangle)$.

All outsiders of $H_t$ are in these products. Conversely no factor in either product lies in $H_t$. Counts for every subspace of $K$ follow by taking its preimage in $V$. If $r=1$, $G_0$ is empty and $P_0$ is full. We prove the remaining quotient assertion next, then lift the product through the lower levels.

## Completing the product in the gap quotient

Assume $r\ge2$. Move individual factors from $G_0$ into $P_0$ as long as the latter stays nonzero. This is a selection within the two disjoint lists. If the resulting product $P$ is full, we are done in $K$. Otherwise write $G$ for the remaining product and put

$$
 \deg P=rm-a,\qquad \deg G=(r-1)m-b.
$$

Here $a\ge1$, $b\ge0$ because $G$ still survives modulo $v$, and $a+b\le\delta_r$ by counting the two lists. In particular $b<m$ and $a\le m$ for all $q\ge2$.

All factors of $G$ annihilate $P$ by maximality. They span at least $r-1$ dimensions since their product has degree greater than $(r-2)m$. The space of linear forms annihilating $P$ is proper, so it is exactly their span, a hyperplane $W$. In coordinates $y_1,\ldots,y_{r-1}$ spanning $W$ and any $x$ outside it,

$$
 P=c\,x^{m-a}y_1^m\cdots y_{r-1}^m,\quad c\ne0.
$$

Indeed multiplication by each $y_i$ kills $P$, forcing exponent $m$ in every surviving monomial. Every hyperplane $U\ne W$ consequently misses at least $m$ factors of $P$. Choose $x\in U\setminus W$ and the first $r-2$ variables inside $U\cap W$. The displayed coefficient needs $m$ factors with nonzero $y_{r-1}$ coordinate.

Write $C$ for the factors of $P$ inside $W$. The number outside $W$ is $h=m+e$ with $e\ge0$, since the hyperplane bound applies to all positions and $G$ is inside. Scale each outside factor to $x+M_i$ with $M_i\in W$. Such rescaling has no effect on nonvanishing. Then

$$
 |C|=(r-1)m-a-e.
$$

**A possible shortcut for $r\ge3$.** If a hyperplane $Y$ of $W$ contains $(r-2)m$ factors of $C$, these give a full product in $Y$. The family projected to $K/Y$ satisfies the dimension-two hypotheses by preimages. Use the dimension-two result to select a full product there. These indices are disjoint from the first group, as a factor projecting to zero cannot be used. Multiplying gives a full product in $K$, since the top monomial in $Y$ kills every term with a further $Y$ variable. This invocation is noncircular. For ambient dimension two every gap has $r\le2$ and this shortcut is never used. Prove that case first, including the lifting step below.

For the remaining cases set $\eta=0$ if $r=2$ and $\eta=1$ otherwise. A hyperplane of $W$ contains at most $(r-2)m-\eta$ factors of $C$, by nonvanishing and the shortcut. Also

$$
 a+2b\le 2\delta_r-1\le m+\eta .
$$

**Selecting disjoint factors.** Complete $G$ to a full product in $W$ by selecting $b$ successive multipliers. Each is either an unused occurrence of $C$, or a difference $(x+M_i)-(x+M_j)$ of two distinct unused outside positions from $P$. Mark both positions used for a difference. We prove that the product can be kept nonzero with at least $m$ outside positions untouched.

1. Take the first $c_0=\min(b,\max(0,m-a-e+\eta))$ multipliers from $C$ alone. Before each choice more than $(r-2)m-\eta$ of its positions remain, so they span $W$. Below top degree some member of any spanning family multiplies the current nonzero product nontrivially.
2. For each further choice all still available single factors and differences together span $W$. Otherwise they lie in a hyperplane $Y'$ of $W$. All unused outside factors would then lie in $Y'+\langle x+M_i\rangle$ for one unused outside index $i$. This hyperplane of $K$ differs from $W$ and contains every unused factor of $P$. Yet before any choice at most $2(b-1)<m$ positions have been used, by $a+2b\le m+\eta$ and $a\ge1$. At least one outside index is available and the hyperplane count just proved makes this impossible.
3. The number of consumed outside positions is at most $2(b-c_0)\le e$. To see this put $s=m-a+\eta\ge2b$. For $e\ge s$ the bound follows from $2b\le s$. For $e<s$, either $c_0=b$ or $2(b-c_0)=2b-2s+2e\le2e-s\le e$.

Multiply the completed product in $W$ by any $m$ untouched outside factors. This gives a nonzero top monomial in $K$ because only the $x$ terms survive. Expand every difference. Each summand uses one position from each disjoint pair, the chosen singles, the reserved outside positions and $G$. No position repeats. The sum is nonzero, so some ordinary product of $rm$ positions is nonzero, including in characteristic two.

## Lifting without reusing positions

If $t=0$, the quotient is already $V$. Otherwise before the gap all moves from $t-1$ were blocked. The receiving level then consisted only of $v$. Any form at $t-1$ nonzero modulo $H_{t-1}$ would be independent of $v$ there since $v\notin H_t$. Two independent variables have nonzero product even for $q=2$. Thus $H_t=H_{t-1}$. The quotient product just constructed uses only levels above $t$. This starts the following descent at $j=t-2$. If $t=1$, there is no further step since $H_1=H_0$.

If the process instead stops without a gap, let $u$ be the highest occupied level. The empty family is immediate. Each top form lies in $H_u$ or it could rise. Since the family spans $V$ by the hyperplane count, $H_u=V$. Start with the empty product in $V/H_u$ and descend from $j=u-1$.

In either case, given a full product modulo $H_{j+1}$ using levels at least $j+2$, use the paper’s [downward step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L46-L68). In $V/H_j$ choose variables $y$ for $H_{j+1}/H_j$ and complementary variables $z$. The nonzero product on $L_{j+1}$ is killed by every $y$ variable, since all moves from $j$ were blocked. It is therefore $y_{\rm top} f(z)$ with $f\ne0$. The [span lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/forms.tex#L21-L35) says the subproducts of the supplied full product span the truncated $z$ algebra. Some subproduct pairs with $f$ to give a nonzero top coefficient, by the complementary-monomial argument. Its positions are disjoint from $L_{j+1}$, and their union with that level gives a full product modulo $H_j$ by homogeneity. At the end $H_0=0$. This completes the linear forms proof.

## Consequences for groups and small parameters

Take $\Gamma$ as at the start, omitting trivial cyclic factors. Apply the criterion to its projected occurrences in $\Gamma/p\Gamma\cong\mathbb F_p^n$. Every generating set contributes at least $r$ outsiders to a codimension-$r$ subspace. Even after $m$ arbitrary deletions, at least $(2r-1)m$ remain. More generally one only needs the displayed $B_r$ counts on that projection.

The resulting full product has $nm$ factors. Its subproducts span the uniform truncated algebra by the span lemma, hence span its quotient by $x_i^{q_i}=0$. Some subproduct has nonzero coefficient of $\prod_i x_i^{q_i-1}$ there. Homogeneity gives it length $d(\Gamma)$. This mixed algebra is $\mathbb F_p[\Gamma]$ via $x_i=X^{g_i}-1$ for the cyclic generators. The map is onto and the dimensions agree, using [the paper’s coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L22-L32). Each actual group factor has the prescribed linear part and all higher contributions vanish at top degree. The resulting nonzero product is killed by every further difference, so all its coefficients are the same nonzero scalar. Expanding proves coverage. The trivial group uses the empty product.

- For $q=2$, the hyperplane condition alone suffices by ordinary linear independence. In the gap argument $a=1,b=0$ whenever a completion is required.
- For $q=3$ the thresholds for codimensions $1,2,3,4$ are $2,5,8,12$. Three bases supply $3,6,9,12$ outsiders respectively. Two can fail already in dimension two by the [paper’s example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/open.tex#L3-L7). At codimension five this general criterion asks for $16$. [The characteristic-three refinement](Three.md) reduces it to the $15$ forced by three bases.
- For any $q\ge3$, $2q-3$ generating sets suffice whenever $n=\dim(\Gamma/p\Gamma)\le m+\lceil q/2\rceil$. Indeed $(2m-1)r\ge B_r$ reduces to $r\le m+\delta_r$ for $r\ge2$, and $r=2$ meets its separate bound.
- After up to $m+\lfloor q/2\rfloor$ deletions from $2m$ generating sets, the same conclusion follows **if** every hyperplane still has at least $m$ outsiders. This last qualification is necessary for a general guarantee, as the cyclic example shows.

## Two small ternary cases

**The rank-three threshold is sharp.** Use the seven forms $z,x,x+z,x-z,y,y+z,y-z$ over $\mathbb F_3$. A plane containing $z$ contains at most one full triple besides $z$. A plane avoiding $z$ contains at most one member of each triple. Thus every hyperplane misses at least three forms and every line misses at least six. Yet $-z$ is missing as a subset sum. Both the $x$ and $y$ coordinates can vanish only by choosing all or none of each corresponding triple, each full triple summing to zero. Every six-factor product vanishes too. A full triple has product $-xz^2$ or $-yz^2$ in the truncated algebra, and any six positions include either both triples or a triple and $z$.

**A prescribed basis in dimension four.** Over $\mathbb F_3$ the eight positions can include any specified one of the three bases. Take it as coordinates. Four more forms are needed whose product has nonzero squarefree coefficient, which is their $4\times4$ permanent. The script enumerates the 63,180 unordered bases of projective directions. Scaling individual forms preserves every nonvanishing test. Except for three bases, each has a triple with a nonzero $3\times3$ permanent on three coordinates. The permanent after adjoining a fourth form is then a nonzero linear functional of that form, so some member of the other basis works. The roles can be reversed.

The three exceptions arise from the three ways of pairing the coordinates. Each pair supplies the sum and difference of its variables. If both remaining bases are exceptional, take the two sums from each. The permanent is $4$ for identical pairings and $2$ for distinct pairings. In the latter case the four pairs form a cycle, and either cyclic orientation contributes one. Both values are nonzero modulo three. This prescribed-basis observation uses the finite enumeration. The main criterion above is independent of it.

## Independent checks

Run `python3 forms.py` with Python 3.10 or newer. [The script](forms.py) enumerates normalized nonzero forms in dimensions two and three over $\mathbb F_3$ and in dimension three over $\mathbb F_2$, testing the indicated boundary sizes and one smaller. It checks the actual top coefficient by polynomial multiplication. It also checks 1,624 nine-occurrence pools in $\mathbb Z/4\oplus\mathbb Z/2$ with nonzero images modulo two and at most six occurrences per projected direction. All have a four-factor nonzero product. See the [log](forms.log).

A separate test exercises the difference step in $\mathbb F_4$ with $\omega^2+\omega+1=0$. Nine legal lowest-source moves reach a gap with $P=x^2(x+y)(x+\omega y)(x+\omega^2y)=x^2y^3$ in the truncated algebra and $G=y^2$. Neither extra $y$ can extend $P$. A difference of an $x$ and the $x+y$ factor completes $G$ to $y^3$, leaving three outside factors untouched. Expansion gives top coefficients $1,0$ in the two summands. This calculation concerns linear forms over a field. Group subset sums above use [integers modulo the prime power](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/intro.tex#L15-L19).

The strengthening is a mathematical proof with finite checks. It has not been formalized in Lean.
