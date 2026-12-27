# Note 154 · A fixed LP can return every minimum at two positive price levels

**There is an exact threshold at three strictly positive prices.** A fixed linear program of polynomial size can return the minimum matching price when every edge costs either 1 or 2. It can even have a bounded feasible region. Some of its output edge coordinates are negative. Requiring nonnegative outputs, or adding a third price, makes the required semidefinite size exponential again.

Here $N$ is even, $E$ is the edge set of $K_N$, $M=N/2$, and the task is to give the correct **value** by minimizing $c\cdot x$ over a single set $K$ independent of the prices. Only the objective coefficients change. The following bounds hold for large even $N$.

| Prices tested | Allowed edge vectors | Size |
| --- | --- | --- |
| Any two fixed strictly positive levels | Signed | Polynomial LP, exact |
| Any two fixed strictly positive levels | Nonnegative | Exponential SDP lower bound, even for fixed additive error |
| Any three fixed strictly positive levels | Signed | Exponential SDP lower bound, even for fixed additive error |
| 1 and 2, plus an arbitrarily small common increase on selected tests | Signed | Exponential SDP lower bound for exact answers |

**Theorem 1.1 survives.** The [overview][overview] discusses costs in the objective. The [paper][main] and [Lean][lean] require projection onto the matching polytope. Our small program can fail even the nonnegativity of the edge coordinates. It cannot represent that polytope. The [earlier price check](README.md) used both menus $\{0,1\}$ and $\{1,2\}$. This settles what happens with the second menu alone. The case of the first menu alone, with no a priori bound on total edge mass, remains open in this audit.

## A polynomial LP with costs only in its objective

We construct a maximization LP with the costs on its right-hand side, then take its dual. We first treat $\{1,2\}$.

1. **Compute the value on bits.** Write $c_e=1+b_e$ with $b_e$ a bit. Use a polynomial-size circuit to compute, for each $j=1,\ldots,M$, the bit saying every perfect matching contains at least $j$ high-price edges. The [polynomial-time matching algorithm][algorithm] suffices. Run it on the bits, compute the minimum number of high-price edges, and compare the result to each $j$. Unrolling a polynomial-time deterministic computation gives a polynomial circuit by recording each tape cell and the machine state at each time. Use AND and NOT gates. The desired value is $M$ plus the sum of the output bits.
2. **Force the scale.** Introduce $t\ge0$ and a variable between 0 and $t$ for each wire. For input wires impose $t+z_e=c_e$. If both prices occur, the coordinate priced at 1 forces $t\le1$ and the one priced at 2 forces $t\ge1$. Thus $t=1$ and the inputs are exactly the bits. For NOT set $w=t-u$. For AND impose $w\le u$, $w\le v$ and $w\ge u+v-t$. At bit inputs these equations and inequalities force every gate to be correct. The scaled output is $g=Mt+\sum_j w_j$.
3. **Handle the two constant vectors.** Add $(N-1)g\le\sum_e(t+z_e)$. Each edge belongs to a uniform perfect matching with probability $1/(N-1)$. The right side divided by $N-1$ is therefore the average cost, so the actual computation at $t=1$ always satisfies this constraint. For constant prices it is exactly the minimum. Thus maximizing $g$ is correct on every test, including the two where the scale need not be unique.
4. **Dualize.** Call the vector of all primal variables $v$. Write the homogeneous inequalities as $Lv\ge0$ and the input equations as $Cv=c$, using two inequalities per homogeneous equality. Write $g=g_0^\top v$. Strong LP duality gives

$$
\min_{x,y}\ c^\top x
\quad\text{subject to}\quad
C^\top x-L^\top y=g_0,\qquad y\ge0.
$$

This is the promised fixed program. Its only dependence on $c$ is in its objective. Split the signed variables into positive and negative parts. There are polynomially many variables and constraints, so the [diagonal matrix convention][def] also gives polynomial semidefinite size.

We can impose common finite bounds on all dual variables by retaining one optimizer per tested vector. For rational levels these bounds need only polynomially many bits. Indeed a standard-form LP with a finite attained optimum has an optimal basic solution. After clearing denominators, Cramer's rule bounds each coordinate by $s!B^s$ for a basis of size $s$ and entries, including the right-hand side, bounded by $B\ge1$. Adding the common box preserves all the values.

The price-independent feasible set above therefore supplies the required exact optimum with a bounded extension. For any fixed $0<a<b$ replace the input equation by $at+(b-a)z_e=c_e$ and the output by $aMt+(b-a)\sum_j w_j$. The same proof works. For a single fixed price, the average of all perfect matchings suffices.

## Why a small program must use large signed outputs

For $c\in\{1,2\}^E$ suppose the infimum over $K$ differs from the true minimum by at most $\eta$. Let $T=x(E)$ denote total edge mass. For each perfect matching $W$, write $p_W$ for the vector pricing $W$ at 1 and the other edges at 2. Suppose for each $W$ there is a witness in $K$ with

$$
p_W\cdot x\le M+\eta+\delta,\qquad T\le M+\Gamma,
$$

where $\delta>0$ and $\Gamma\ge0$. This assumption concerns just one witness per matching.

For every $A\subseteq E$ the vector $p_W-\mathbf1_A+2\mathbf1$ is the sum of two tested vectors. Take the all-ones vector plus the indicator of $E\setminus(A\cap W)$ and the all-ones vector plus the indicator of $E\setminus(W\cup A)$. Both are minimized by $W$. Adding their lower bounds gives

$$
3M-|A\cap W|-2\eta\le p_W\cdot x-x(A)+2T.
$$

Consequently the sum of the positive parts of $x-\mathbf1_W$ is at most $3\eta+2\Gamma+\delta$, by choosing $A$ where that difference is positive.

Use [the graph in Theorem 5.3][odd] on a large even number $m$ of vertices. Repeat it $t$ times, $tm\le N$, with a fixed pairing of the remaining vertices. Let $z_e$ sum the $t$ copies of the coordinate for edge $e$. Let $F$ be the edges outside the copies and padding pairs. Form the following set of outputs on the smaller graph, extending by zero on absent edges and diagonal pairs.

$$
y=(z-u+v)/t,\qquad x\in K,\quad u,v\ge0,\qquad
\sum_e u_e+x(F)+(T-M)\le 3\eta+3\Gamma+\delta.
$$

It contains every perfect matching of that graph. Repeat the matching and pad to obtain $W$. Take the witness above and correct each coordinate of $z$ to its target with $u,v$. The cost $\sum u_e+x(F)$ is bounded by the total positive excess, since the copied edges are disjoint from $F$.

For any odd set $U$ in the smaller graph, start with unit prices. Increase to 2 on $F$ and on the copied cut edges. Every perfect matching pays at least $M+t/2$, since each copy of $U$ needs a crossing and one edge pays for at most two. The tested inequality and the correction budget imply

$$
t\,y(\delta U)\ge t/2-4\eta-3\Gamma-\delta.
$$

If $K$ has SDP size $r$, the new formulation has size at most $r+3m+1$ by adding nonnegative diagonal coordinates for $u,v$ and the unused budget. With $t$ copies, the resulting odd-cut bound is $1-\varepsilon$ for $\varepsilon=1/2+(4\eta+3\Gamma+\delta)/t$. Whenever $\varepsilon<1$, the [formal degree-three bound][odd] therefore gives, for absolute $b_0>0$,

$$
r\ge\left(\frac12-\frac{4\eta+3\Gamma+\delta}{t}\right)2^{b_0m}-3m-2.
$$

**Nonnegative outputs.** Every near minimizer has $T\le p_W\cdot x\le M+\eta+\delta$. Taking a sufficiently large fixed $t$ and the largest even $m\le N/t$ proves exponential size at any fixed error.

**Signed outputs.** For any polynomial-size exact formulation take $\delta=1$, $m$ an even integer of order $\log N$ large enough that $2^{b_0m}$ dominates the polynomial, and $t=\lfloor N/m\rfloor$. The displayed inequality rules out $\Gamma=t/12$. Thus for some $W$, every point within one unit of the minimum has total mass above $M+\Omega(N/\log N)$. Its mass off $W$ is $p_W\cdot x-T$, so the negative coordinates there have total magnitude $\Omega(N/\log N)$ as well.

**A tiny increase.** Test additionally $p_W+\lambda\mathbf1$ for each $W$, with any $\lambda>0$, even depending on $N$. With exact values choose a point within $\xi$ of this shifted optimum. The all-ones and unshifted tests give $T\ge M$ and $p_W\cdot x\ge M$. Hence $T\le M+\xi/\lambda$ and $p_W\cdot x\le M+\xi$. Let $\xi$ tend to zero in the bound with $t=1$. There is no need for the optimum to be attained.

## Why any third positive price suffices

Take $0<a<b<c$ and $h=\min(b-a,c-b)$. Price $W$ at $b$ and the other edges at $c$. For any $A$, lowering the prices on $A$ by $h$ gives a convex combination of tests pricing the edges of $W$ at $a,b$ and all others at $b,c$. Every such test is minimized by $W$. Their common lower bound relative to $W$ therefore holds after averaging. A point within $\delta$ of the unlowered infimum has positive excess at most $B=(2\eta+\delta)/h$, by subtracting as before. In particular $T-M\le B$.

Use the same copies and correction, now with the budget

$$
\sum_e u_e+x(F)+\frac{a}{c-a}(T-M)\le \left(1+\frac{a}{c-a}\right)B .
$$

Charging $a$ everywhere except $c$ on the copied cut and $F$ gives $ty(\delta U)\ge t/2-\eta/(c-a)-(1+a/(c-a))B$. For fixed prices and error, a large constant $t$ again suffices. At $1,2,3$ one can instead charge 2 on the copied cut and 3 on $F$, counting both crossings of inter-copy edges. This gives $ty(\delta U)\ge t-7\eta-3\delta$ using the budget $\sum u_e+2x(F)+(T-M)\le3B$.

For just $0<a<b$ and nonnegative outputs, the price $a$ on $W$ and $b$ elsewhere forces $T\le M+(\eta+\delta)/a$. To check the excess, lower each off-matching price to $a$ in any chosen subset and separately raise any subset of prices on $W$ to $b$. Both changes keep $W$ optimal. The first bounds all off-matching positive mass by $(2\eta+\delta)/(b-a)$. The second bounds total deficits on $W$ by the same amount. Hence total positive excess is at most $(\eta+\delta)/a+(2\eta+\delta)/(b-a)$ by adding the deficits to $T-M$. Use this as $B$ in the preceding copy argument with low and high prices $a,b$.

The signed vectors in this analysis are outputs of a projection. They are distinct from the [negative slack entry in finding 39](../../formula-matching/Witness.md), which cannot equal the trace product of PSD factors. All arguments assume even order as in [finding 7](../../formula-matching/Witness.md). None produces a small formulation that outputs genuine matching vectors.

## Verification and limits

[The exact checker](menus.py) constructs a finite threshold circuit and certifies every price vector at orders four and six. It supplies a Boolean primal point and combines gate inequalities with nonnegative multipliers, checking the dual identity coefficient by coefficient in integers. At order four it also tests all objectives against all distinct returned vectors. The checker enumerates matchings for these small orders. The general polynomial size argument above uses the polynomial-time algorithm. [Lean](Menus.lean) checks the scale, the AND gate, the two-test subtraction and the two final cut calculations. The circuit simulation, LP duality, graph reduction and asymptotic arguments are written proofs. We did not rebuild the upstream project.

Use Python 3 and Lean 4.34.1 with Mathlib on the search path. Compare the [finite checks](menus.log) and [Lean output](gate_lean.log).

~~~sh
python3 -B menus.py | diff -u menus.log -
lean -j1 -DautoImplicit=false Menus.lean | diff -u gate_lean.log -
~~~

[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/README.md#L5-L7
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/intro.tex#L14-L18
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L18-L27
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/intro.tex#L5-L6
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/tex/proof.tex#L13-L17
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000154-matching-no-small-sdp/lean/MatchingSDP/Statements.lean#L29-L38
