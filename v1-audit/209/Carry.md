# Note 209 · How close to zero error does OR still require degree n−1?

Let $e_n$ be the minimum possible worst-input error of a random polynomial of degree at most $n-2$ for OR. The [previous endpoint calculation](README.md#the-lower-endpoint-and-the-output-convention) places degree $n-1$ at error $2^{-n}$. The [finite certificates and counting bound](Rational.md) show that even a fixed multiple of that error still requires $n-1$ for large $n$. Here we check the other direction by constructing an explicit law. Over every characteristic-zero field,

$$
(1-o(1))\frac{\log n}{\log\log n}
\ \le\ 2^n e_n\ \le\ \log_2 n+O(\sqrt{\log n}).
$$

Thus $2^n e_n=(\log n)^{1+o(1)}$. The bounds leave a factor of order $\log\log n$ between them. This tests the [theorem's lower error range][main] under the exact [pointwise convention][def]. It gives no counterexample.

## Every degree threshold is strict

For fixed $n\ge2$, the optimal worst error strictly decreases as the allowed degree increases from zero to $n$. To see this, [condition on correctness at zero](Fixing.md) and use the minimum possible worst nonzero-input support probability $b$ of a random polynomial $Q$ normalized by $Q(0)=1$. The optimal error is $b/(1+b)$. For degree below $n$, $b>0$ by the [exact degree][exact] of OR and finiteness of the set of support patterns. Replace $Q$ by $(1-x_i)Q$ with an independent uniformly random coordinate $i$. This preserves normalization and reduces the worst probability to at most $(1-1/n)b$. The extra degree therefore strictly helps.

It follows that the degree drops to **exactly** $n-2$ at $e_n$. This threshold lies in the stated error interval for $n\ge3$. The three-bit law has error $5/16$ and adjoining an input by replacing $P$ with $P+x_{n+1}(1-P)$ never increases the error. The two-bit threshold is $1/2$, outside that interval.

## Cancel the two highest degrees

Set $t=\lceil(\log_2 n)/2\rceil$. Form $2t+3$ random rows of $n$ bits called $U,A_0,B_0,\ldots,A_t,B_t$. Their integer coefficients are $1,1,-1,2,-2,\ldots,2^t,-2^t$. For each coordinate independently do the following.

1. Draw a fair bit $u$ for the first row and a fresh fair bit $v$.
2. If $u=0$, put $(v,v)$ in every pair.
3. If $u=1$, choose $J$ with probability $2^{-j-1}$ at $j<t$ and $2^{-t}$ at $j=t$. Put $(1,0)$ below $J$, $(0,1)$ at $J$ and $(v,v)$ above $J$.

For the resulting rows $z_i$ and coefficients $c_i$ we have $\sum c_i=1$ and $\sum c_i z_i=0$ coordinatewise, since $1+\sum_{j<J}2^j=2^J$. Using the multilinear indicator $\delta_z$ of a single vertex, return

$$
P=1-\delta_0+\sum_i c_i(-1)^{|z_i|}\delta_{z_i}.
$$

The coefficient on all $n$ bits is $(-1)^n(-1+\sum c_i)=0$. For the product omitting just bit $a$, the same calculation uses $\sum_{i:(z_i)_a=0}c_i=1$. Thus every draw has degree at most $n-2$, including draws with a zero row, repeated rows or cancellation. Every error occurs at a sampled row.

## Bound the error at each input

All but the last pair of rows are uniform because $\Pr[J=j]=\Pr[J>j]$ for $j<t$ conditional on $u=1$. The final two rows have independent coordinates within each row, with bit probabilities $(1\pm\gamma)/2$ for $\gamma=2^{-t-1}$. The rows can be dependent on one another.

For either exceptional row $X$, let $r_X(z)=2^n\Pr[X=z]$. Its expected value at the row itself satisfies

$$
\mathbb E[r_X(X)]=2^n\sum_z\Pr[X=z]^2=(1+\gamma^2)^n\le e^{1/4}<4/3.
$$

Set $B=3+\lceil\sqrt{2t+1}\rceil$. Condition on **both** exceptional rows satisfying $r_X(X)\le B$. This discards at most $8/(3B)$ of the mass by Markov's inequality and a union bound. The event is chosen independently of the input being tested. On the retained draws, before renormalizing, each exceptional row contributes at most $B2^{-n}$ probability to any fixed input and each other row at most $2^{-n}$. Consequently

$$
2^n e_n\le\frac{2t+1+2B}{1-8/(3B)}.
$$

All draws and probabilities are finite. The polynomial may take non-Boolean values when wrong, as the definition permits. The upper estimate follows because $2t+1=\log_2 n+O(1)$.

[Python](carry.py) checks all column choices and all input values through five bits, including the multilinear coefficients. For six through sixteen bits it enumerates column multisets with their exact multiplicities. Coordinate symmetry makes the error constant within each weight layer. At sixteen bits the conditioning actually removes some draws. The [transcript](carry.log) gives errors of this construction, which need not be optimal. Run `python3 -I -B carry.py | diff -u carry.log -`. The general construction is a written proof.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L30
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L23-L38
[exact]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Contrasts.lean#L17-L33
