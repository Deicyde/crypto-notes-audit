# Finding 55 · A regular cover with the same count and a very different normal core

The [4,096-sheet example](https://github.com/Deicyde/crypto-notes-audit/blob/1d382fee744437b2a8d66502da89a20c0635aa52/additional-checks/note195_ring.py) lies outside the formal regularity hypothesis. **A regular cover on exactly 4,096 sheets has the same 577 independent solutions.** The two covers continue to have exactly the same dimension after intersection with every congruence level. By contrast, passing to the normal core of the original cover takes $2048\cdot 2^{2048}$ sheets and changes its normalized dimension. These statements concern the original matrix.

There are also many further limits for chains **normal in the original free group**. Put $L=\lim_m\nu(N_m)$ over the construction field. The [earlier construction](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Exact.md) gave $L/n$. Here we obtain
$$
\boxed{\qquad \frac{L-4+1/r_1+1/r_2+1/r_3+1/r_4}{n}\qquad}
$$
for every positive integer $n$ and $r_i$ independently any positive integer or $\infty$, with $1/\infty=0$. All indices are powers of $p$ when the finite parameters are powers of $p$ and the infinite terms are approached by powers of $p$. In particular, $L-1+1/r$ for $2\le r\le\infty$ lies strictly between $L/2$ and $L$, since $L\ge4$. These values cannot be $L/n$ for any integer $n$.

## 1. A partial ring with deleted crossings

Use the [paper's notation and equation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L35) with $q=h^2$, $d=2h$, $m\ge2$, $D_m=[H:N_m]$, and $S_m$ the space of congruence solutions of dimension $D_m\nu(N_m)$. Each base crossing $(x,y)$ has $D_m$ lifted points. The labels $x$ vary along a row, and $y$ along a column. We work with right actions as in the matrix equation. Normality below means normality in $H$, as in the [definition of a residual chain](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L7-L13).

Choose nonzero label sets $A,B$ of size $a=q-2d$ each. Since $h\ge8$, we have $a\ge2d$. For $h=8$ this includes **every** choice $A=B$ in the [formal ring example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L139-L147).

Take an extra finite label set $\Omega$ and a permutation $\sigma$ of it. At the points in $A\times B$ match a column of label $i$ with the row of label $i\sigma$, retaining the ordinary congruence matching. Elsewhere match the same label. Now **delete** some or all crossing conditions over
$$
Z\subseteq U\times B^c,\qquad U\subseteq A^c,\quad |U|\le d-1.
$$
Complements are relative to the field. The following holds even if all conditions over $Z$ are deleted.

**Partial-ring lemma.** Every solution consists of one full congruence solution per label, identical on each cycle of $\sigma$. This is stronger than erasing a single rectangle of side $q-2d$. The ring and the extra crossing together already exceed that side in finding 55.

### A weight with constant fiber sum

Use the [one-degree extension](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Degree.md) to choose a function $w_0$ on the congruence cover having line degrees at most $d-1$ and equal to a single-point indicator on the fiber over $(0,0)$. Its fiber sums form a function $T$ on the base grid with $T(0,0)=1$. The space of such sums from all functions of these line degrees is closed under translations of the grid, because left translation by $G/N_m$ preserves lines and realizes every position shift. It contains the constant one. Indeed the grid translation group is a finite $p$-group acting on this nonzero finite vector space. Nontrivial orbits have size divisible by $p$, so the number of fixed vectors is a positive multiple of $p$. A nonzero fixed vector is constant, and we can scale it. Choose $w$ of line degrees at most $d-1$ whose fiber sum is one everywhere.

### Reducing the discrepancy to the base grid

Inside the partial solution space let $V$ consist of the tuples of full ordinary congruence solutions constant on $\sigma$ cycles. It is exactly the subspace where every **ordinary** crossing agrees in every label. Indeed, on $A\times B$ ordinary agreement and the prescribed matching then make solutions for $i$ and $i\sigma$ equal over all lifted crossings there. Interpolate first along rows over $B$ and then along all columns, using $a>d$ in both directions.

If the quotient by $V$ were nonzero, the $p$-group $H/N_m$ acting by left translation on the congruence sheets would fix a nonzero class, by the same orbit count. Choose a representative. Its ordinary column-minus-row discrepancy in each label $i$ is invariant under this group since all translates differ from the representative by elements of $V$. Thus it is a function $F_i(x,y)$ on the base grid, supported in $(A\times B)\cup Z$. At each $y\in B$, its restriction to $x\in A$ has degree at most $d$ in $x$. In fact the column equals the row of label $i\sigma$ there, so the discrepancy is the difference of two row polynomials on any one fixed lifted row.

For every polynomial $P$ of degree at most $a-1$ in each variable,
$$
\sum_{x,y} F_i(x,y)P(x,y)=0 .
$$
To see this, sum the ordinary discrepancies upstairs against $wP$. The fiber sums of $w$ give the left side. On the other hand the column and row sums separately vanish since the line degrees of the products are at most $d+(d-1)+(a-1)=q-2$. This uses the field power sums, including the zero sum of constants.

### Why the deleted crossings cannot support a discrepancy

Let $L_x$ be the Lagrange basis polynomial at $x$ for the nodes $A$, and $M_y$ the one at $y$ for the nodes $B$. Taking $P=L_xM_y$ gives, for $x\in A,\ y\in B$,
$$
F_i(x,y)=-\sum_{(u,v)\in Z} F_i(u,v)L_x(u)M_y(v).
\tag{1}
$$
For $u\in A^c$, the function $x\mapsto L_x(u)$ on $A$ is represented by a nonzero scalar times the polynomial
$$
J_u(X)=\prod_{c\in A^c,\ c\ne u}(X-c).
$$
Indeed if $D(X)=\prod_{x\in A}(X-x)$ and $E(X)=\prod_{c\in A^c}(X-c)$, then $DE=X^q-X$ gives $D'(x)E(x)=-1$ at each node. Thus $L_x(u)=D(u)E(x)/(x-u)=D(u)J_u(x)$. Every $J_u$ has degree $2d-1<a$. They are independent, by evaluation on $A^c$.

A nonzero combination with $u\in U$ vanishes on $A^c\setminus U$, hence has degree at least $2d-|U|\ge d+1$. For fixed $y\in B$, the right side of (1) therefore cannot agree on $A$ with a polynomial of degree at most $d$ unless it is zero. Both degrees are below $a$. Independence first in $x$ and then by the identical argument for the weight vectors on $B$ gives $F_i(u,v)=0$ for every deleted crossing. Equation (1) now gives zero on the ring too. This contradicts our choice of class and proves the lemma.

## 2. An orbit formula for the original matrix

Use $k\le4$ special crossings in a two-by-two rectangle of nonzero labels outside $A,B$, with arbitrary permutations $\tau_1,\ldots,\tau_k$ there. Assume that $\sigma$ and these permutations together act transitively on $\Omega$. The [free generators of $H$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L93-L102) realize the indicated permutations at their respective crossings and act trivially elsewhere. Let $Y$ be a point stabilizer. Set
$$
s=|\Omega|,\qquad b=\#\text{orbits of }\langle\sigma\rangle,\qquad
b_i=\#\text{orbits of }\langle\sigma,\tau_i\rangle .
$$
Then
$$
\boxed{\quad [H:Y\cap N_m]=sD_m,\qquad
\nu(Y\cap N_m)=\frac{b(\nu(N_m)-k)+\sum_i b_i}{s}.\quad}
\tag{2}
$$

First ignore the special equations. The partial-ring lemma leaves $b$ copies of $S_m$. The restriction to the $k$ special fibers is onto independently in each copy by [two-by-two interpolation](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Degree.md). Restoring crossing $i$ identifies the values on its entire fiber inside each orbit of $\langle\sigma,\tau_i\rangle$, since the ordinary congruence matching already holds. This costs exactly $(b-b_i)D_m$ dimensions. The conditions for the different fibers have independent costs by the surjectivity. This gives the claimed dimension before normalization.

The product action on the labels and congruence sheets is transitive. Indeed an orbit indicator gives a solution by putting the indicator of the sheet at every row and column on that sheet. By the lemma, each label gives a full congruence solution. The indicator is constant on each line, hence constant for that label by connectedness of the congruence cover. All these constants agree by transitivity on $\Omega$. So a nonempty orbit is the entire product. Its stabilizer at the identity sheet and the chosen label is $Y\cap N_m$, proving the index and (2).

## 3. What happens to the example in finding 55?

Take $q=64$, $n\ge2$ ring positions and $r\ge2$ copies. At the extra crossing outside the ring block compare the following actions.

| Action | Sheets | Cycles of $\sigma$ | Normalized dimension after intersecting $N_m$ |
|---|---:|---:|---:|
| Turn the copies at position one only | $nr$ | $r$ | $(\nu(N_m)-1+1/r)/n$ |
| Turn the copies at every position | $nr$ | $r$ | $(\nu(N_m)-1+1/r)/n$ |
| Use the normal core of the first stabilizer | $nr^n$ | $r^n$ | $(\nu(N_m)-1+1/r^n)/n$ |

Here $k=1$ and $b_1=1$ throughout. The second action is the regular action of $C_n\times C_r$. The first is the [switched action](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Exact.md) of the earlier example. Its conjugates of the single switch independently rotate the copies at each of the $n$ positions. They generate $C_r^n$, with trivial intersection with the ring rotations, which permute the factors. Its permutation image is therefore $C_r^n\rtimes C_n$. The normal core, the intersection of all conjugates of the stabilizer, is the kernel of this action. Its cover uses the **regular action** of that whole image. The ring generator still has order $n$, giving the last row.

At $n=2048,r=2,m=2$ the first two actions each have dimension $2\cdot289-1=577$. The third has dimension $288\cdot 2^{2048}+1$. The decrease in normalized dimension on passing to the core is $(1/2-2^{-2048})/2048$ at every level, and persists in the limit. Since $N_m$ is normal, taking the core commutes with intersection with $N_m$. The regular cover in the second row has the same size as the first and is a different construction from the much larger core.

## 4. Normal chains and an obstruction within this family

For a regular action of a finite group $P$ generated by $\sigma,\tau_1,\ldots,\tau_k$, set $n=|\langle\sigma\rangle|$ and $r_i=[\langle\sigma,\tau_i\rangle:\langle\sigma\rangle]$. Counting cosets in (2) gives exactly
$$
\nu(Y\cap N_m)=\frac{\nu(N_m)-k+\sum_i 1/r_i}{n}.
$$
This allows all finite parameter choices by taking $P=C_n\times\prod_i C_{r_i}$ with the separate cyclic generators. A trivial factor simply leaves its crossing unchanged. To reach an infinite parameter $r_i$, replace it at stage $m$ by $p^m$ and use reduction maps at successive stages. The kernels in $H$ are nested and normal. Intersecting them with $N_m$ forces trivial intersection, with index $D_m$ times the group order by (2). This proves the formula at the start by taking $k=4$. Using a growing ring order gives the limit zero. All statements concern the construction field, before the [change of scalars](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125).

There is a genuine limitation here. Even allowing arbitrary finite groups $P$ and arbitrary changing choices at every stage, the set of possible limiting values from these regular actions intersected with $N_m$ is exactly the displayed family together with zero. Indeed pad to four terms with $r_i=1$. Extract a subsequence along which each of the five integer parameters is either constant or tends to infinity. The formula then forces a listed value or zero. Conversely the direct products attain all of them with normal residual chains. The same classification holds within this construction for $p$-groups with the parameters restricted to powers of $p$ or infinity.

Thus this countable family cannot give a whole interval by taking more elaborate finite groups. It still has nested accumulation points. For example with $n=1$ and the four $r_i$ powers of $p$, successively letting one more parameter tend to infinity gives four successive levels of limits ending at $L-4$. This does not classify general normal chains or determine $L$. The [interval result for towers with irregular composites](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Towers.md) has different hypotheses.

## Verification

Run **python3 -B normal.py** and compare [normal.log](normal.log). The [script](normal.py) checks interpolation weights, finite permutation images, the orbit counts and sample dimensions. These finite checks support the written proofs. No Lean formalization of the new results is claimed.
