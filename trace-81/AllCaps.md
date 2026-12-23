# Note 195 · A closed formula at the third trace level

Equation (5) of [Duality](Duality.md) reduces the dimension at $m=2$ to small spaces on $D_j$. Here we compute all of them for $j=3$ over every prime field of line parameters, including different caps on the two line directions. This also gives the dimensions for every cap on the original field of line parameters at $m=2,j=3$.

Let $w(s,t)=\dim W_{s,t}(D_3)$. Use the [trace coordinates](FirstLayer.md) $(x,y,z)\in\mathbb F_p^3$ and $c=z-xy$. Rows fix $y,z$ and vary $x$. Columns fix $x,c$ and vary $y$. Values of functions lie in $\mathbb F_q$. A negative cap gives zero dimension. Replace each cap above $p-1$ by $p-1$.

For $0\le s,t\le p-1$ set $P(s,t)=(s+1)(t+1)(s+t+2)/2$ as an **integer**. Then
$$
\boxed{
w(s,t)=
\begin{cases}
P(s,t),&s+t\le p-2,\\
p^2(s+t+2-p)+P(p-2-s,p-2-t),&s+t\ge p-1.
\end{cases}}
$$
The second line follows from the first by [complementary degrees](Duality.md), applied on $p^3$ points with line length $p$. There are $p^2$ lines in each direction. A complementary cap of $-1$ makes its $P$ factor zero. It remains to prove the first line.

## An independent set

Suppose $s+t\le p-2$. For each triple
$$
0\le i\le s,\quad 0\le j\le t,\quad 0\le K\le s+t-i-j
$$
choose one splitting $K=a+b$ with $0\le a\le t-j$ and $0\le b\le s-i$. Use the function $x^i y^j z^a c^b$. Its row degree is at most $i+b$ and its column degree is at most $j+a$. As a polynomial in $z$ the coefficient at its highest power $K$ is $x^iy^j$. All these top coefficients at any fixed $K$ are independent on the full grid. Descending through $K$ proves independence of the chosen functions. Their number is
$$
\sum_{i=0}^s\sum_{j=0}^t(s+t-i-j+1)=P(s,t).
$$

## A matching upper bound

Write a nonzero solution in the unique reduced coordinates
$$
f=\sum_{k=0}^{p-1} A_k(x,y) z^k
 =\sum_{k=0}^{p-1} B_k(x,y)c^k,
\qquad \deg_x A_k\le s,\quad \deg_y B_k\le t .
$$
All individual degrees are below $p$, reducing by $X^p=X$ in each variable. Changing height by $z=c+xy$ preserves the highest degree $K$ and gives $A_K=B_K$. A nonzero coefficient of $x^i y^j$ there therefore has $i\le s$ and $j\le t$. We claim $K\le s+t-i-j$.

Otherwise put $u=s-i$, $v=t-j$ and $R=u+v+1$. We have $R\le K$ and $R\le p-1-i-j$. For $0\le r\le R$ let $a_r,b_r$ be the coefficients of $x^{i+r}y^{j+r}$ in $A_{K-r},B_{K-r}$ respectively. The change of coordinates gives
$$
b_r=\sum_{\ell=0}^r\binom{K-\ell}{r-\ell} a_\ell.
\tag{1}
$$
To see why reduction cannot create an extra contribution, consider the $x$ exponent in $A_{K-\ell}$ before multiplication by $(xy)^{r-\ell}$. Its intended value is $i+\ell$, with $i+r\le p-1$. Another possible exponent in $[0,p-1]$ would have to differ by $p-1$. An exponent $p-1$ in place of zero requires $i=\ell=0$ and is excluded by the degree of $A_K$. An exponent zero in place of $p-1$ requires $i+\ell=p-1$, forcing $\ell=r$. There is then no multiplication and the two powers differ at zero. The same argument for $y$ uses $A_K=B_K$ and the cap $t$. Comparing coefficients on the full field is essential here.

Now $a_\ell=0$ for $\ell>u$ and $b_r=0$ for $r>v$. Equation (1) for $r=v+1,\ldots,v+u+1$ is a square homogeneous system in $a_0,\ldots,a_u$. Divide row $r$ by $\binom Kr$ and multiply column $\ell$ by $(K)_\ell=K(K-1)\cdots(K-\ell+1)$. These factors are units since $K<p$. The entries become $(r)_\ell$, including zero when $\ell>r$. The falling factorials from degree zero to $u$ form a polynomial basis. Evaluation at the $u+1$ distinct row indices is invertible. Hence $a_0=0$, a contradiction.

Subtract the matching functions from the independent set to cancel the entire top coefficient and repeat at lower heights. This proves spanning and the formula.

## Check

[The checker](allcaps.py) uses [point-value elimination](firstlayer.py) on every pair of degree caps for $p=2,3,5,7$. It also checks agreement of the two expressions at $s+t=p-2$. Run **python3 -B allcaps.py** and compare [the log](allcaps.log). This finite check is independent of the polynomial-basis argument.
