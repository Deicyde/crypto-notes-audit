# Note 209 · Does a single draw have to get every input right?

**No. At 1,048,575 bits the reduction has error on every fixed input below 0.000154, yet its chance of getting every input right is less than $1.412\times10^{-70}$.** These probabilities concern the random masks before evaluating any polynomials. [Corollary 1.3][paper] survives. The [formal definition][degree] asks for a pointwise guarantee and the [averaging step][random] uses exactly that.

## An actual maximum family of sensitive blocks

Let $n=2^s-1$, $s\ge2$. Use the function $g$ that returns OR of the remaining bits when $x_1=0$ and returns $1-x_2$ otherwise. At zero every single flip changes the answer. This is the only such point. When $x_1=1$, flipping bit three has no effect. When $x_1=0$ and another bit is set, at least one flip among the last $n-1$ bits leaves their OR unchanged. So the [maximum family][blocks] of $n$ disjoint sensitive blocks must be all singletons at zero. The [reduction][near] gives $g$ itself up to relabelling.

For the [actual samples][samples], let $A$ be the matrix of $16s$ masks and $H_A$ the OR of $g$ on all masked inputs. There are 16 independent rows at each rate $q_j=1/(4\cdot2^j)$ for $0\le j<s$. Define

$$
m=\prod_j(1-q_j)^{16},\qquad
h=\prod_j(q_j^2+(1-q_j)^2)^{16}.
$$

These are the probabilities of an empty column and of two specified columns coinciding. On any input of weight $w>0$ a row at rate $q$ misses with probability $(1-q)^w$, except when both first bits are set, when it is $q^2+(1-q)^w$. Both are at most $1-q$. Every singleton attains the worst error $m$.

For simultaneous success, every column must be nonempty and the first two must differ. These conditions suffice. If both special bits are set, a row selecting exactly one of them gives one regardless of the other bits. Otherwise a row selecting any set bit suffices. Independence of columns gives

$$
\Pr[H_A=\mathrm{OR}_n]=(1-m)^{n-2}\big((1-m)^2-(h-m^2)\big).
$$

This decays exponentially since $m\ge(1-\sum q_j)^{16}\ge2^{-16}$. At $s=20$ the exact pointwise maximum is between 0.0001533740 and 0.0001533741. Simultaneous success is between $1.4112$ and $1.4113$ times $10^{-70}$.

## Can the two degree costs actually occur together?

**Yes, as separate costs. Their product overestimates the degree of the combined function by a factor of order $(\log s)^2$ on this family.** Work over the reals, taking the least $t$ with $256s<2^t$. We use [Theorem 1.2 and its matching upper bound][or] to measure the costs in [the composition][compose].

With probability tending to one, every row in the first $\lfloor s/2\rfloor$ scales has at least $2^{s/3}$ private columns outside the first two, meaning columns selected by that row alone. For row $j$ their count is binomial with mean $(n-2)q_jm/(1-q_j)\ge 2^{s/2-19}$ for large $s$. Chebyshev's inequality and a union bound over at most $16s$ rows suffice.

* Using one private bit per such row realizes a full cube on those outputs, with the others zero. Even on attainable outputs the outer OR at error $1/16$ needs degree $\Theta(\log s)=\Theta(t)$.
* Each such row contains an OR on at least $2^{s/3}$ bits by setting $x_1=0$. Its degree grows from $\Theta(s)$ at error $1/3$ to $\Theta(st)$ at error $2^{-t}$. For the upper bounds, combine the two branches with the linear selectors $x_1,1-x_1$. Only the selected branch needs to be right.
* Yet $H_A$ itself needs just $\Theta(s)$ degree at the [combined error][budget] $1/16+16s\,2^{-t}$, between $1/16$ and $1/8$. At $x_1=0$ it is OR on the union of the selected remaining bits. At $x_1=1$ each row gives either an OR, the constant one, or $1-x_2$. Their OR is constant or an OR of literals. The same two selectors suffice. The first branch gives the matching lower bound.

## Error accounting

Even a wrong answer outside the Boolean cube causes no extra loss. In the [multilinear majority][amplify], a strict majority of correct votes forces every Boolean completion to agree. All inconsistent interpolation terms vanish and the remaining weights sum to one. For $X$ correct votes in $18t$ independent trials,

$$
\Pr[X\le9t]\le2^{9t}\mathbb{E}[2^{-X}]\le 2^{9t}(2/3)^{18t}=(8/9)^{9t}\le2^{-t}.
$$

Thus the [union bound][union] only needs the inner answers on the given input. The total error is at most $1/16+16s\,2^{-t}+1/16\le3/16$. An overestimate of degree is safe in the [direction used for the lower bound][application]. This test does not remove either factor uniformly for all functions.

[Python](many.py) computes the full law on truth tables for three and seven bits, tests all 65,536 four-row masks on four bits, bounds the large example by outward integer rounding and checks the exact binomial tail through 1,152 votes. [Results](many.log) reproduce with `python3 -I -B many.py | diff -u many.log -`. The general arguments are written proofs. This check did not run Lean. The degree estimates are conditional on the OR bounds under review.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L34-L38
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L23-L42
[random]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Composition.lean#L49-L59
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Sensitivity.lean#L13-L28
[near]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/ManyBlocks.lean#L18-L35
[samples]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Construction.lean#L48-L56
[or]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L21-L46
[compose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/ManyBlocks.lean#L37-L54
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/ManyBlocks.lean#L55-L61
[amplify]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Composition.lean#L61-L100
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction/Composition.lean#L33-L47
[application]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/AnyFunction.lean#L34-L49
