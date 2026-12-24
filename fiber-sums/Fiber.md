# Note 195 · The exact cost of an arbitrary fiber in the two smallest fields

Let $h$ be a power of $p$ with $h>2p$ and $q=h^2$. In the [congruence cover](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L26) $G/N_m$, let $b_m$ be the least common line-degree cap allowing *arbitrary* data above one base point. All base points give the same answer by left translation. Here the extra trace quotient plays no role.

| Level | Least possible degree $b_m$ |
|---|---|
| $m=2$ | $0$ |
| $m=3$ | $h-1$ |
| $m\ge4$ in characteristic two or at $q=81$ | $2h-1$ |
| $m\ge4$ in the remaining settings | $2h-2\le b_m\le2h-1$ |

In particular over the field of 64 elements the exact threshold is seven at level three and exactly fifteen thereafter. The [earlier finite calculation](https://github.com/Deicyde/crypto-notes-audit/blob/9b374c012c8fa8f1f822c4aa6ea6e5bdc46f45d1/findings-62-65/Shift.md) found seven at that one field. The [improved extension lemma](https://github.com/Deicyde/crypto-notes-audit/blob/99c419058fef5b22b5406e0121bbfbfd27107989/grid-covers/Degree.md) gives the all-level upper bound. The paper uses $2h$, so the obstruction here leaves the theorem intact.

The lower bound is stronger than the failure of a particular extension algorithm. At $m\ge4$ and any degree at most $2h-3$, the values on **every** full fiber must sum to zero. An indicator of a single point on a fiber therefore has no extension. In characteristic two and over the field of 81 elements this also holds at degree $2h-2$. This does not by itself imply a zero limit for the normalized dimension.

## A test away from the axes

For a solution $f$ of degree at most $b<q-1$, let $S(x,y)$ be its sum on the fiber at position $(x,y)$. The sum over an entire lifted line is zero by finite-field power sums. Thus all row and column totals of $S$ vanish and
$$
S(0,0)=\sum_{x,y\ne0}S(x,y).
$$
To show $S(0,0)=0$ it suffices to express 1 on these punctured coordinates as a sum of the following two types of functions, with $n=q-1$.

* Along each row with $y\ne0$, a constant depending on the row times $x^{-u}$, where $u\bmod n$ lies in $[b+1,n-1]$.
* Along each column with $x\ne0$, a constant depending on the column times $y^{-u}$ with the same residue requirement.

Indeed each such term multiplied by $f$ has zero sum on the corresponding punctured line, since no exponent is divisible by $n$. The parameters $x,y$ differ from the line parameters only by translation.

## Level three

Write $t=[z^2]g_{11}$ and $c=-[z^2]g_{22}$, so $t=c+x^h y$. The first coordinate is fixed on rows and the second on columns. These are the [surface coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L65-L116) and they still exist at every higher level. At $m=3$ the functions $t^i(c^h)^j$ for $0\le i,j<h$ have degrees at most $h-1$ on both kinds of lines. Here $c^h=t^h-xy^h$. Their restrictions at the origin give exactly the powers of $t$ from zero through $q-1$, a basis of the functions on the fiber. This proves the upper bound.

On the punctured coordinates put $T=t/(x^h y)$ and $C=c/(x^h y)=T-1$. In $(1-T)^{h-1}=(-C)^{h-1}$, the term on the right has column weight $h-1$ and every nonconstant term on the left has row weight $hi$ for $1\le i\le h-1$. Moving those terms across gives the test for $b=h-2$.

## The next coefficient

For $m\ge4$ put
$$
v=[z^3]g_{21},\qquad w=v+cy,\qquad
A=\frac{v}{x^h y^2},\qquad W=\frac{w}{x^h y^2},\qquad Z=A+T.
$$
Right multiplication by $u_1$ preserves $v$. A right column step by $s$ changes $v$ by $-cs$ and fixes $c$, hence preserves $w$. We have
$$
W=A+C=Z-1.
$$
Thus $C^iW^j$ has column weight $i+2j$, whereas a homogeneous polynomial of total degree $k$ in $T,A$ has row weight $hk$. We construct a polynomial with all column weights reducing into $[2h-2,n-1]$. On expanding it in $T,A$ we obtain one plus terms whose row weights modulo $n$ are in that same range. This suffices for $b=2h-3$.

### Odd characteristic

Choose $k_j=0$ for $1\le j\le h-2$ except for $k_{(h+1)/2}=(h-3)/2$. Use the polynomial
$$
P=W^{h-1}+\sum_{j=1}^{h-2}\binom{h-2}{j}W^{hj}(1+W)(-W)^{k_j}.
$$
The first weight is $2h-2$. For $1\le j\le(h-1)/2$ the other weights $2hj,2hj+2$ lie in the required interval. At $j=(h+1)/2$ they reduce to $2h-2,2h$. For the larger indices they reduce to values from $3h+1$ through $q-4h+3$.

In row coordinates $W^{h-1}=\sum_{i=0}^{h-1} Z^i$ and $W^h=Z^h-1$. Terms of degrees $hj+1$ in $Z$ combine to
$$
Z\sum_{j=0}^{h-2}\binom{h-2}{j}(Z^h-1)^j
=Z^{h(h-2)+1}.
$$
Indeed $(1+W)(-W)^{k_j}=Z(1-Z)^{k_j}$ has linear coefficient one and degree below $h$. The surviving displayed term has row weight $2h-2$ modulo $n$. All other nonconstant terms have degree $hj+i$ with $0\le j\le h-2$ and $2\le i\le h-1$, hence row weight reducing to $j+hi$ in the required interval.

## The other third-order coefficient gives an exact threshold

Set $u=[z^3]g_{12}$, which is constant along columns, and $v'=t x^h-u$, which is constant along rows. Indeed under a row step by $s$, the change to $u$ is $t s^h$. Write
$$
B=\frac{v'}{x^{2h}y},\qquad D=C-\frac{u}{x^{2h}y}=B-1.
$$
Recall $W=Z-1$, where $Z=A+T$. A monomial $D^iW^j$ has column weight $i+2j$. In the expansion in $B,Z$, a monomial $B^a Z^k$ has row weight $h(2a+k)$. Thus the same test works with these two variables.

### All binary settings

Now $h$ is a multiple of eight. Use
$$
P=\sum_{r=1}^3 D^{rh/2}W^{(4-r)h/4}+
  \sum_{r=4}^{2h-1}D^{rh/2}.
$$
The column weights start at $2h$ and end at $q-h/2$. Since $2h$ is a power of two, the geometric sum from $r=0$ to $2h-1$ equals $(D^{h/2}+1)^{2h-1}=B^{q-h/2}$. Thus
$$
P=1+B^{q-h/2}+\sum_{r=1}^3
(1+B^{h/2})^r\bigl(1+(1+Z^{h/4})^{4-r}\bigr).
$$
The first nonconstant term has row weight $2h(q-h/2)$, congruent to $2h-1$ modulo $q-1$. All remaining terms have exponents $a=sh/2,\ k=jh/4$ for $0\le s\le3,\ 1\le j\le3$. Their weights reduce to $s+jq/4$ between $2h$ and $q-2$. This rules out degree $2h-2$ for every level from four on.

### The field of 81 elements

Here $h=9$. An explicit polynomial over $\mathbb F_3$ suffices. The [short certificate](seventeen.py) gives its 30 monomials with coefficients. Direct expansion of $D=B-1$ and $W=Z-1$ gives one plus terms with $9(2a+k)$ reducing to at least 17 modulo 80. Each column weight also reduces to at least 17. Thus no degree-16 extension can have nonzero fiber sum. Combined with the upper bound, this proves the exact threshold 17 at every $m\ge4$.

The use of normalized coordinates above needs no assumption that $T,A,B$ vary independently. All identities hold as polynomial identities, and reduction of exponents on field elements uses only $x^q=x$. The argument already applies at $m=4$ and all larger $m$, since the required matrix coefficients are still defined.

## Reproduction

Run **python3 -B fiber.py** and **python3 -B seventeen.py** and compare [the general check](fiber.log) and [the certificate log](seventeen.log). The [first checker](fiber.py) tests both general formulas by exact expansion at sample parameters. The [second checker](seventeen.py) verifies the full coefficient identity for the field of 81 elements. These are written arguments with exact finite checks.
