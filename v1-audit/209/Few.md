# Note 209 · Does the few-block bound require error amplification?

**No.** For a [Boolean function depending on all $n$ inputs][definitions], let $s$ be its [block sensitivity][blocks] and $d$ its probabilistic degree at error $1/3$ over any field. We get

$$
n < (s+2)^{4d}
$$

in place of [the formal exponent $432(d+1)$][few]. This checks the lower-bound direction of [Corollary 1.3][cor] independently of the [amplification][amplify] and [shattering estimates][shatter]. The upper-bound example also passes a separate test below. Incorrect polynomial outputs can be arbitrary field elements throughout.

## A test at the original error rate

Suppose we have $m>0$ addresses $y_i$ on some input bits. For each Boolean word $z$ of length $m$, set the remaining data bits as a function of $z$ alone so that the output at $y_i$ is $z_i$. Some single polynomial $P$ of degree at most $d$ is correct on at least two thirds of all pairs $(z,i)$ by averaging. Write $P_z$ for its data substitution. Each $P_z-P_0$ has address degree at most $d-1$, because the terms independent of the data cancel. Here $d\ge1$ since the function is nonconstant.

Let $D$ be the dimension of the space of degree-at-most-$(d-1)$ evaluations on these addresses. If $a_z$ coordinates match the target, count pairs $(z,S)$ where $S$ is **any subset** of those coordinates. Convexity gives the left inequality below.

$$
2^{5m/3}\le\sum_z 2^{a_z}\le \sum_{S\subseteq[m]}2^D 2^{m-|S|}=2^D 3^m.
$$

Indeed, on $S$ the evaluation vectors lie in a fixed affine space of dimension at most $D$, translated by $P_0$. Projection onto at most $D$ independent coordinates determines the vector, giving at most $2^D$ Boolean restrictions. The other labels are unrestricted. Hence $(32/27)^m\le 2^{3D}$ and **$m<13D$**, since $32^{13}>8\cdot27^{13}$.

## Extracting the test

Assume $n>0$, so $s\ge1$. For each bit $i$ take an edge of the cube where flipping it changes the value. At each endpoint start with the singleton $i$ and greedily add disjoint inclusion-minimal sensitive blocks until maximal. Each such block has size at most $s$ because every bit in it becomes sensitive on flipping the block. Their union certifies the value, since a disagreeing input would give another disjoint sensitive block. This is [the certificate argument][cert] with one forced singleton.

Combining both endpoints gives at most $2s(s-1)$ other bits whose fixed values let $i$ control the output, possibly with reversed sign. Join each $i$ to those other bits. Every induced subgraph has average degree at most $4s(s-1)$ by counting outgoing choices. Greedily taking a least-degree vertex and removing its neighbors gives an independent set of size at least $n/(2s-1)^2$.

Use that set for data. Color the other bits independently with $R=(s+2)^4-1$ colors and give all bits of a color the same address variable. A control survives unless two of its oppositely prescribed bits collide. There are at most $s^2(s-1)^2$ such pairs per control. By averaging, the number $m$ retained can satisfy

$$
m\ge\frac{n}{(2s-1)^2}\left(1-\frac{s^2(s-1)^2}{R}\right)>\frac{13n}{R}.
$$

For the strict inequality subtract $13(2s-1)^2$ from $R-s^2(s-1)^2$. The result is $10u^3+u^2+56u+67$ for $u=s-1$. Set the colors prescribed by each retained bit’s control and fill unused colors arbitrarily to obtain its address. Write each desired label or its complement into that data bit according to the sign of the control. No control uses any other data bit. The addresses are necessarily distinct, since two data bits can be given different target labels. The substitution cannot increase degree. Products of $d-1$ choices from the variables and the constant one span the evaluation space, so $D\le(R+1)^{d-1}$. Together these bounds give the claim, also immediate for $n=0$.

For characteristic zero, the [existing many-block estimate][many] gives $\log_2 s\le950400 t^2 d$ under the [combination lemma's hypotheses][combine]. Thus $\sqrt{\log_2 n}\le1950 t d$, using $\log_2(s+2)\le\log_2 s+2$ and $t,d\ge1$. This still uses the OR lower bound on the many-block side.

## Test on the actual upper-bound witness

The [construction][witness] uses $r=\lfloor\sqrt{\log_2 n}\rfloor+1$, $q=2^r$ choices per digit, and $m=n-rq$ data bits. On the [assigned unary addresses][lookup] it reads the selected bit. A basis for functions on one valid digit consists of one and $q-1$ indicators. In a monomial, two distinct indicators of the same digit multiply to zero and repeated indicators collapse. Replacing the omitted indicator by one minus the others therefore leaves products involving at most $d-1$ nonconstant digits. These span all evaluations of that degree, even after restricting to assigned addresses. This gives two checks independent of the OR theorem, valid for **every** injection of data bits into addresses.

* At $n=2^{r^2}-1$, $r\ge7$, we get $d\ge r+1$. Otherwise at least one digit is constant in each basis product, so $D\le r q^{r-1}$, yet $m>13r q^{r-1}$.
* Throughout $2^{(r-1)^2}\le n<2^{r^2}$, $r\ge10$, we get $d\ge r-1$. Otherwise at least three digits are constant and $D\le\binom r3 q^{r-3}$, yet $m>13\binom r3 q^{r-3}$.

For the first comparison divide by $q^{r-1}$ and use $q-1>13r$. For the second divide by $q^{r-3}$ and use $2q-1>13\binom r3$. In both cases the omitted correction is below one. The inequalities hold at the stated starting points and persist because the right sides grow by a factor less than two per step. These lower bounds apply to the constructed family alone.

## Replay

[Python](few.py) checks 6,768 oriented control witnesses on representatives of all essential four-bit truth tables and the weighted count on all 2,452 affine subspaces of the ternary field in dimension four. It also checks the [finite cutoffs](few.log) and a four-address test. At degree one, the data coefficients do not depend on the address. At most one agrees as a vector with its requested coordinate unit vector. At each other address a nonzero linear difference can vanish on at most half the data words. The optimum is 40 correct pairs out of 64, attained by always returning the first bit. The general proof is written. This test does not rebuild Lean.

~~~sh
python3 -I -B few.py | diff -u few.log -
~~~

[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L29-L42
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Sensitivity.lean#L13-L25
[few]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/FewBlocks.lean#L63-L92
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L34-L38
[amplify]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Composition.lean#L76-L99
[shatter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Shattering.lean#L80-L98
[cert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Sensitivity.lean#L42-L72
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/ManyBlocks.lean#L63-L75
[combine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction.lean#L34-L49
[witness]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction.lean#L64-L75
[lookup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Addressing.lean#L79-L94
