# What exactly does the minimization recover?

**The fit can cost four times as much as the best linear fit to the original input.** This is sharp for the construction in the proof. [Theorem 1.3][claim] compares the cost with the input’s *additivity defect*. It makes no optimality claim.

Write $d(f,g)$ for the mean rank of $f(x)-g(x)$ and $r(f)$ for the mean rank of $f(x)+f(y)-f(x+y)$ over independent uniform inputs. The [change of variables][change] preserves this mean. Let $S f(x)=(f(x)-f(-x))/2$ for odd primes and $S f=f$ in characteristic two. We analyze this [specific choice of odd part][odd]. The existential statement of that lemma alone would allow other choices.

## Why every minimizer works, even at the endpoint

[Lean][minimum] minimizes $J_C(g)=d(Sf,g)+C r(g)$ over odd maps, with $C=4{,}500{,}000$. For any [allowed correction][step] from $g$ to $g'$,

$$
J_C(g')-J_C(g)\le 10^6 r(g)+C(r(g')-r(g))\le (10^6-C/4)r(g).
$$

For $C>4{,}000{,}000$ a positive defect would give a strict improvement. At equality, suppose there is a minimizer with positive defect. Among those choose one with **least positive** defect, possible since the set is finite. Both inequalities must be equalities. In particular $r(g')=3r(g)/4>0$, so $g'$ would be another minimizer with smaller positive defect. A last jump to zero would have strictly lowered the cost.

Thus at either weight the minimizers are exactly the nearest linear maps to $Sf$. Zero mean rank implies additivity on every pair, and additivity gives linearity over the prime field. All linear maps are odd. The search set contains the zero map. Even for $n=0$ the domain has one point, and empty matrix dimensions give only zero ranks.

Both $r(Sf)$ and $d(f,Sf)$ are at most $2r(f)$. Comparing with $Sf$ gives coefficients $9{,}000{,}002$ using Lean’s chosen weight and $8{,}000{,}002$ using the endpoint. The latter matches the [paper’s geometric sum][rounds]. The same minimizers satisfy both estimates.

## Which fit can be worse?

For *any* linear $L$, put $E=f-L$. At odd primes the two differences $f-Sf$ and $Sf-L$ are respectively the half-sum and half-difference of $E(x),E(-x)$. Each has mean rank at most $2d(f,L)$. For any minimizer $M$ above,

$$
d(f,M)\le d(f,Sf)+d(Sf,M)\le d(f,Sf)+d(Sf,L)\le4d(f,L).
$$

Over $\mathbb F_5$ take scalar matrices and let $f(1)=2$ with all other values zero. Then $Sf$ equals the identity at $\pm1$ and vanishes elsewhere. The slopes zero and one both cost $2/5$ against $Sf$. Against $f$ their costs are **$1/5$ and $4/5$**, respectively. The input defect is $10/25$, so either choice easily meets the theorem.

Even unique fits approach this factor. For a prime $p\ge7$ put $h=(p-1)/2$ and $k=\lfloor h/2\rfloor+1$. Set $f(x)=2x$ at $x=1,\ldots,k$ and zero elsewhere. On the $2h$ nonzero points, slopes zero and two match $f$ at $2h-k$ and $k$ points, respectively. All other slopes miss every point. For $Sf$, slopes zero and one match $2h-2k$ and $2k$ points. Thus the unique best slopes change from zero to one, with ratio $2h/k\to4$.

[Exact enumeration](iteration.py) checks both objectives on every odd candidate and all scalar input tables on the prime fields of orders three and five. [The log](iteration.log) also records five larger examples. [Theorem 2.1][use] uses only the stated mean bound on a subspace, which suffices for the [later trilinear estimate][later]. No later argument needs either the nearest fit to $f$ or a particular tie choice.

[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L51-L56
[change]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest.lean#L20-L22
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest.lean#L26-L54
[minimum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest.lean#L56-L79
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/LinearityTest/Correction.lean#L181-L209
[rounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/test.tex#L165-L176
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/FreimanRuzsa.lean#L117-L136
[later]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/InverseU4.lean#L43-L75
