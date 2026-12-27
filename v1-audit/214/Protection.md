# Notes 214 and 218 · Can cancellation destroy the last required row?

**No.** We tried to break the lower bound for essential covers at its sharpest case, $2k-1$ available variables for $k$ equations. One equation may have only one copy in the matrix. A legal split can remove it, and returning it directly to the permanent can make the permanent zero. But a single row exchange or a single reduction of the determinant always restores it. The calculation below derives both headline applications from [ordinary splitting][bare] without assuming the [protected-row conclusion][refined]. It does not independently prove ordinary splitting.

## A failure on admissible inputs

Use the three binary variables $x,y,z$ and forms $x-y$ and $x+y+z$. Each singleton uses at least one variable and together they use exactly three. Match the rows $d=(1,-1,0)$, $b=(1,1,1)$ and a second copy of $b$ to the columns in order. Taking the first entry for the determinant leaves a permanent of two. The full permanent is zero. So simply putting $d$ back fails. Exchanging $d$ for one copy of $b$ instead gives a determinant of one and a complementary permanent of minus one.

For $d=(1,0,0)$ and $b=(0,1,1)$ the same split shows why an exchange alone cannot suffice either. Both potential replacements have zero in the chosen column. Here the full permanent is two.

## An independent identity for all sizes

Fix a successful split. If the row to protect occurs in the determinant, put it first, followed by the ordered rows $L$. Write $I$ for the ordered determinant columns, $E$ for the complementary rows and $H$ for the complementary columns. Use distinct indices even for identical copies. Let $D(e)=\det A[(e,L),I]$ and $u_i$ be the first-row cofactor in column $i$ of this determinant. The cofactors are independent of $e$. Then

$$
\begin{aligned}
 \sum_{i\in I}u_i\operatorname{per} A[(d,E),(i,H)]
 &=D(d)\operatorname{per} A[E,H]\\
 &\quad+\sum_{e\in E}D(e)\operatorname{per} A[(d,E\setminus\{e\}),H].
\end{aligned}
$$

Expand each permanent on the left along column $i$. Group the terms according to the row used there. For every row $e$ the sum over $i$ gives $\sum_i u_i A_{ei}=D(e)$, proving the identity.

Every copy of $d$ in $E$ contributes exactly the first term on the right again. With $q$ extra copies the combined contribution is $q+1$ times a nonzero number, still nonzero in characteristic zero. If a term on the left is nonzero, move $d$ and the corresponding column out of the determinant. Otherwise some term on the right from a different row must be nonzero, so swap that row with $d$. No other copy of $d$ was in the determinant, since it was nonsingular. The resulting determinant omits the entire designated row family.

## Why this reaches both main results

Give each variable $c_i$ labelled columns and each form $b_j$ labelled rows. Under the [weighted Hall inequalities][refined], any subset of copies sees all columns of its underlying forms, enough even for their full multiplicities. Match the rows and discard unused columns. The resulting square matrix has a nonzero generalized diagonal. Apply ordinary splitting and the identity above when protection is needed.

The determinant can take at most one copy of each original row or column. If its chosen labels come from rows $J$ and columns $I$, their original minor is nonsingular. If variable $i$ has $h_i$ remaining copies, the permanent equals $\prod_i h_i!$ times the coefficient of $\prod_i y_i^{h_i}$ in the product of the remaining forms. Each selection has exactly that many assignments of labels. Multiplying by $\prod_{i\in I}y_i$ stays within the capacities, since each of those variables lost one column. This recovers the entire [refined conclusion in Lean][lean]. The empty row set uses the constant one.

* **Graph weights.** The [graph count][tokens] pays for two copies of every form except those involving just one variable. These get one copy. If such a row goes to the determinant, its unique variable must be among the deleted columns. Different such rows require distinct variables, by nonsingularity. Thus the restored column factors supply all these forms up to nonzero constants. The resulting polynomial is divisible by the product of all edge forms. A divisor inherits a surviving monomial within the capacities, since polynomials with no such monomial form an ideal. The [list argument][lists] now allows the prescribed vertex offsets and all three choices per edge. The graph proof does not need the protected row.
* **Essential covers.** If all nonempty sets of $k$ equations use at least $2k-1$ variables, [submodularity][tight] puts one row in every tight set. Indeed, the slack $|N(J)|-2|J|$ is at least minus one, vanishes on the empty set and is submodular, so intersections of tight sets are tight. Use any row if none are tight. Give this row one copy and all others two, with one column per variable. Hall holds and protection keeps the single copy. Every other form still occurs at least once. The same divisor argument gives a squarefree monomial, hence an uncovered vertex by [the counting criterion's last step][lists]. An empty system also misses a vertex. The [contrapositive used in Note 218][import] therefore holds for every frozen face, even when equations coalesce or become constant. The [largest crowded subset argument][growth] yields $n\le2m-2$ for an essential cover of size $m$. The [matching upper construction][upper] is independent of splitting.

## Replay

The [integer test](exchange.py) checked every successful split of all 19,768 matrices of orders zero through three with entries zero or plus or minus one. There were 164,149 successful splits. Marking each determinant row in turn gave 245,618 cases. Only a reduction worked in 144,842, only an exchange in 36,320, and both in 64,456. Of the total, 10,312 had another identical row in the permanent. The [log](exchange.log) includes the two admissible examples above. The general proof is written mathematics. This check did not rebuild Lean.

~~~sh
python3 -B exchange.py | diff -u exchange.log -
~~~

[bare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/intro.tex#L38-L42
[refined]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/forms.tex#L13-L21
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L71-L78
[tokens]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/twice.tex#L66-L75
[tight]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/forms.tex#L31-L45
[lists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/forms.tex#L48-L64
[import]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/lean/EssentialCovers/CrowdedSet.lean#L18-L39
[growth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/grow.tex#L39-L46
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/tex/intro.tex#L10-L20
