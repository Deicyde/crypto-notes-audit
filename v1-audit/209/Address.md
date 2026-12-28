# Note 209 · Can unused addresses hide irrelevant variables?

**No. Even a table containing just one data bit exposes a full NOR on all address positions and that bit.** The [formal upper bound][formal] of [Corollary 1.3][paper] survives. We give an independent pointwise construction of degree at most $6\sqrt{\log_2 n}$ for **every** $n\ge2$ over every field. It does not use the OR lower bound or the disputed rounds.

## The actual witnesses

In the [addressing construction][address], $r$ digits have $s$ positions each. Assign $a\ge1$ data bits to distinct digit strings. An input is accepted exactly when every digit has a unique one and the matching data bit exists and is set. Under a uniform input the acceptance probability is only $a/2^{rs+1}$. An average-error test could accept the constant zero polynomial.

Fix any data bit. Set all the others to zero. There is now exactly one accepting point on the remaining $rs+1$ bits. After complementing the appropriate coordinates this is NOR. Thus every address position matters, including positions unused by every assigned string. Each data bit matters by the same argument. The exact polynomial degree is $rs+1$ in every field. The restriction gives the lower bound by the nonzero top coefficient of the multilinear NOR polynomial. Summing the exact address indicators times their data bits gives the upper bound.

For the [source's parameters][length], put $m=\lfloor\log_2 n\rfloor$, $r=\lfloor\sqrt m\rfloor+1$, $s=2^r$, $a=n-rs$. The exact cutoff for the two [packing inequalities][pack] to hold permanently is **25**. At 24 the table would be empty. From 25 through 511 we have $r=3$. Thereafter $2r\le m$, so $rs<2^{2r}\le n$. In all cases $n<2^{r^2}=s^r$.

The NOR restriction and [Theorem 1.2][lower] give degree at least $\log_2(rs+1)/3300$ at error one third in characteristic zero. Substituting constants, complementing bits and subtracting the output from one preserve the degree bound. The construction below gives degree at most $5r+2\lceil\log_2 r\rceil+3$ for these same witnesses. Thus their probabilistic degree really is of order $\sqrt{\log n}$, conditional on Theorem 1.2. The [separate counting proof](Few.md) gives the same order for these witnesses over any field without Theorem 1.2. Neither restriction proves the lower bound for other functions.

## A direct check of the pointwise error

Use the [lookup sum][lookup] of degree $r+1$. Each summand is a data bit times the $r$ positions of its address. If no digit has two ones, this sum already gives the correct answer. Otherwise the required answer is zero, even if many summands survive.

Take the $M=r\binom{s}{2}$ products $z_i$ of pairs of distinct positions within each digit. For $r\ge1,s\ge2$, set $k=\lceil\log_2 M\rceil$. For each $j=0,\ldots,k+1$, independently select each pair with probability $2^{-j}$ and multiply the lookup sum by

$$
1-\sum_{i\text{ selected at }j} z_i.
$$

This finite law has degree at most $r+2k+5$. The [error test][definition] is per input. If exactly $w>0$ pair products equal one, the chance a given factor sees exactly one of them is $wq(1-q)^{w-1}$ at rate $q$. Such a factor sets the entire answer to zero. No union bound over addresses is required.

[Exact rational arithmetic](address.py) bounds the probability of missing at every rate by **5/16**. Here is the reduction to finitely many inequalities.

* Extra rates only help. Take $k=\lceil\log_2 w\rceil$ and check $w=1,\ldots,63$ directly.
* For $w\ge64$, write $u=w/2^k$. Partition $[1/2,1]$ into 64 equal intervals. Use just four rates, with $wq$ equal to $4u,2u,u,u/2$. If a scaled interval is $[A,B]$, its hit probability is at least $A(1-B/64)^{64}$, since $(1-B/t)^t$ increases for $t>B$. On each interval the product of the four resulting miss bounds is below $31/100$.

Equality at $5/16$ occurs with two binary digits, all four positions on and exactly one data bit set. The extra rate matters even on the actual parameters. At $n=512$ with all bits set there are 480 clashes. Over the reals, dropping the last rate in this alternative law raises the error from below $3/10$ to above $2/5$. The [source uses a different schedule][orig].

## Covering every input length

For $1\le m\le31$, use an ordinary binary address with $h=\lceil\log_2 n\rceil<n$ bits and $n-h$ data bits. Unused addresses return zero. The same restriction proves dependence on every bit, and exact degree $h+1\le m+2\le6\sqrt m$ suffices.

For $32\le m\le255$, the [ten rows of the log](address.log) give the parameters for each interval $[L,H]$. The check verifies $rs<2^L$, $2^{H+1}\le s^r$ and $(r+2k+5)^2\le36L$.

For $t=\lfloor\sqrt m\rfloor\ge16$, take $r=2(t+1)$ and $s=2^{\lceil(t+1)/2\rceil}$. Then $s^r\ge2^{(t+1)^2}>n$. Also $\lceil\log_2 r\rceil\le t/2$ by checking 16 and 17 and advancing by two. Thus $\log_2(rs)\le t+1<m$ and $r+2k+5\le5t+9\le6t$.

Run `python3 -I -B address.py | diff -u address.log -`. The test also checks 1,261,168 table and input pairs on four small layouts. The general argument is written and does not rebuild Lean.

[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L55-L60
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L34-L38
[address]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Addressing.lean#L16-L46
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction.lean#L62-L75
[pack]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Addressing.lean#L79-L94
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L30
[lookup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Addressing.lean#L50-L77
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L29-L43
[orig]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Construction.lean#L48-L56
