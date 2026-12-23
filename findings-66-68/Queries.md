# Note 148 · Exactly how many quantum queries are needed?

In the arbitrary-state phase query model, **two queries suffice and one cannot achieve error at most one third once each list has at least eight entries.** The smaller cases take zero queries at lengths one and two, and one query at length four. With [the source’s numbered gates](Gates.md), length four requires two queries. This sharpens the upper bound in the source. It leaves the circuit lower bound and oracle separation intact. See [the length audit](Forrelation.md) for extensions off powers of two.

The distinction matters because the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/intro.tex#L7-L9) and [Lean statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L18-L27) give two separate guarantees. One call has acceptance probability $(1+F)/2$. A constant number of calls achieves the required worst-case error. The [Lean proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Quantum.lean#L134-L144) uses 100 trials for the second guarantee. The authors do not claim that those 100 are necessary or that the first guarantee alone achieves error $1/3$.

## Counting a query

At $N=2^k$, let $W_{ij}=(-1)^{i\cdot j}$ on $k$-bit strings with the dot product taken modulo two. Write $H=W/\sqrt N$, $S=x^\top Wy$, $D=N\sqrt N$ and $F=S/D$. The [sign lists and promise](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L21-L42) require yes if $F\ge3/5$ and no if $|F|\le1/100$. Other inputs impose no accuracy condition.

One [phase call](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Queries.lean#L27-L28) acts on a list selector, a position and an enable bit. It multiplies each enabled basis state by the corresponding sign in the selected list. Disabled states are unchanged. The list selector may be in superposition. There is no extra charge for including both lists in that superposition. The [algorithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Queries.lean#L45-L76) has an arbitrary input-independent starting state, finite workspace, a fixed unitary after each call and a classical output function of the final measurement. The results here count individual calls, with no charge for those fixed operations. One parallel call to several copies is a different resource.

## Two calls suffice

Run the [one-call test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Quantum.lean#L85-L113) twice on independent registers. Accept if both pass, or if an independent five-bit uniform integer is less than three. This fits the sequential query model by storing the first register in the workspace and swapping the fresh one into the query register. Measure only at the end. The acceptance probability is

$$
P(F)=\frac{3}{32}+\frac{29}{32}\left(\frac{1+F}{2}\right)^2.
$$

It is increasing on $[-1,1]$. On yes inputs $P\ge539/800>2/3$. On no inputs $P\le415829/1280000<1/3$.

## The best possible one-call error

For $k\ge2$, write

$$
Y=4\left\lceil\frac{3D}{20}\right\rceil,\qquad
R=4\left\lfloor\frac{D}{400}\right\rfloor .
$$

The smallest yes score is $Y/D$ and the largest no score is $R/D$. Constructions proving attainment appear below. The **minimum worst-case error among all one-call algorithms** is

$$
e_*=\frac{D+R}{2D+R+Y}.
$$

| Entries per list | Smallest yes score | Largest no score | Optimal one-call error |
|---:|---:|---:|---:|
| 4 | 1 | 0 | $1/3$ |
| 8 | $1/\sqrt2$ | 0 | $(4-\sqrt2)/7$ |
| 16 | $5/8$ | 0 | $8/21$ |
| Limit along powers of two | $3/5$ | $1/100$ | $101/261$ |

For $N\ge8$, $Y\lt 3D/5+4\lt D$, hence $e_*>1/3$. At $N=4$ a zero-query algorithm cannot distinguish the two nonempty promise sets. At $N=1,2$ there are only yes inputs within the promise, as shown [here](Forrelation.md). Constant acceptance suffices there.

### Why every one-call algorithm satisfies the lower bound

Take the actual amplitude expressions **before simplifying any squares of signs to one**. Each amplitude after a single call and the fixed unitary is a complex linear combination of $1,x_i,y_j$. This accounts for arbitrary workspace, disabled addresses and all interference between the two lists. [Acceptance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/States.lean#L45-L46) is a sum of squared absolute values of those forms. Call this real quadratic expression $q(x,y)$. Crucially, it remains nonnegative on arbitrary real vectors. It need not be a probability there.

Choose independent uniform $k$-bit strings $u,v$ and an independent uniform sign $g$. Transform the two lists by

$$
x'_i=gW_{iv}x_{i\oplus u},\qquad
y'_j=gW_{uj}W_{uv}y_{j\oplus v}.
$$

The identity $W_{ij}W_{iv}W_{uj}W_{uv}=W_{i\oplus u,j\oplus v}$ preserves $S$ exactly. Every promised pair goes to a pair with the **same** answer. Average $q(x',y')$ over these choices.

* The random sign removes every linear term.
* For distinct indices in the first list, the product of their two characters averages to zero over $v$. In the second list the same holds over $u$. The mean squares are $\|x\|^2/N$ and $\|y\|^2/N$.
* The mixed moment is $\mathbb E[x'_i y'_j]=W_{ij}S/N^2$. Indeed $(i\oplus u,j\oplus v)$ runs over every pair once and the sign identity supplies its Walsh coefficient.

Thus on real pairs with $\|x\|=\|y\|=\sqrt N$ the average equals a single affine function $p(F)=a+bF$. On signs it obeys the original worst-case accuracy requirements. On the two real spheres it remains nonnegative. In particular $p(-1)\ge0$ by taking $y$ all ones and $x=-Hy$. This last evaluation is a property of the sum of squares. It requires neither an admissible oracle for those real vectors nor a sign pair of score $-1$, which does not exist at $N=8$.

Suppose the worst-case error is $e$. Since $p(Y/D)\ge1-e$ and $p(R/D)\le e$, affine interpolation gives

$$
(D+Y)e \ \ge\ (D+Y)p(R/D)
=(D+R)p(Y/D)+(Y-R)p(-1)
\ \ge\ (D+R)(1-e).
$$

Rearranging gives $e\ge e_*$. Equality is achievable. Run the one-query test and accept on a successful test with independent probability $2D/(2D+R+Y)$. A fixed workspace qubit with squared amplitudes equal to this probability and its complement implements the coin in the query model. The resulting acceptance $(D+DF)/(2D+R+Y)$ has error $e_*$ at both endpoints. This exact optimum allows arbitrary initial states. The two-query upper bound above only needs fair bits.

### Why both rounded endpoints occur at every size

For $N\ge4$, $S$ is a multiple of four. The all-ones pair gives $S=N$, and flipping one sign changes it by twice a sum of an even number of signs. Thus no promised pair can improve either rounded endpoint. We construct a pair for each target $A\in\{Y,R\}$.

Use the sign vector $b=(1,1,1,-1)^{\otimes j}$ of length $m=4^j$, with $L=\sqrt m$. It has first coordinate one, sum $L$, and $W_m b=L b$ by the four-entry identity and the tensor product rule. There are $(m+L)/2$ plus and $(m-L)/2$ minus entries.

**Even $k$.** At $N=4$ take $x=y=b$ for $S=8$ and flip two entries of $x$ for $S=0$. For $k\ge4$ take $m=N$. Flip the first coordinate of $b$ to obtain $y$, so $Wy=L b-2\mathbf1$. Make $x$ from $b$ by flipping $t_+$ plus entries and $t_-$ minus entries. For $t=t_++t_-$ and $\rho=t_+-t_-$ this gives

$$
S=(N-2-2t)L+4\rho .
$$

Choose $t$ nearest to $(D-2L-A)/(2L)$ among integers of the parity of $A/4$. The distance is at most one. Set $\rho=(A-D+2L+2tL)/4$. As $4$ divides $L$, $\rho$ is integral and of the chosen parity, with $|\rho|\le L/2$. For $L\ge8$,

$$
L/2\le N/5-2-2/L\le t\le N/2
$$

using $0\le A\le3D/5+4$. Both counts $(t\pm\rho)/2$ are nonnegative and at most $(N+L)/4\le(N-L)/2$. At $L=4$ use $(t,\rho)=(2,0)$ for $A=40$ and $(6,-2)$ for $A=0$.

**Odd $k\ge3$.** Put $m=N/2=L^2$. Start with $y=(b,b)$ and flip its first entry. Then $Wy=(2L b,0)-2\mathbf1$. Let $t$ be nearest to $(2Lm-A)/(4L)$. We have $0\le t\le m/2$ since $0\le A\le2Lm$. For the last inequality use $Y<3D/5+4$ and $D=2\sqrt2 L^3$ when $L\ge4$, and $Y=16$ for $L=2$.

Form the first half of $x$ from $b$ by flipping $\lceil t/2\rceil$ plus entries and $\lfloor t/2\rfloor$ minus entries. Each count is at most $m/4\le(m-L)/2$. The resulting sum $u$ is $L$ or $L-2$. Give the second half of $x$ sum

$$
v=\frac{2L(m-2t)-A}{2}-u .
$$

This is even. Rounding $t$ gives $|v+u|\le L$, hence $|v|\le2L\le m$, so the required signs exist. Now $S=2L(m-2t)-2(u+v)=A$.

## Uniform oracle circuits

The source's [uniform circuit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/QuantumCircuit.lean#L42-L54) uses two language queries to obtain [acceptance $F^2$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/QuantumCircuit.lean#L157-L173), followed by an [OR of three copies](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Repetition.lean#L124-L133). That gives six calls. The two-query construction above can also be implemented in the [uniform program model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Efficient.lean#L61-L80).

Prepare the selector and the $k$ position qubits in uniform superposition. Use the [language gate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Efficient.lean#L99-L105) at length $k+1$ with answer qubit $|-\rangle$ to apply the selected sign in one call. Apply $H$ to the position register only when the selector is one, then apply a single-qubit Hadamard to the selector and test it for zero. The two branch states before this final Hadamard are $x/\sqrt N$ and $Hy/\sqrt N$, with overlap $F$. This implements the required one-call trial.

For clarity, the [numbered gates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Efficient.lean#L41-L47) allow the needed controlled single-qubit Hadamard exactly. Let $h$ denote that single-qubit Hadamard without control, $T=\operatorname{diag}(1,e^{i\pi/4})$, $B=T^2$, and $U=B h T h B^\dagger$. Then $UZU^\dagger=h$. Conjugate controlled-$Z$ by $U$ on the target, using a target Hadamard on each side of CNOT for controlled-$Z$. The two control blocks are exactly $I$ and $h$. Applying this fixed gate list to each of the $k$ positions implements the controlled transform. Two independent trials plus five Hadamards for the coin give a linearly sized circuit with polynomial-time generation and classical postprocessing.

This gives a two-call upper bound for **every** oracle whose tables satisfy the promise at all lengths. The one-call lower bound applies to a solver that must work across all such oracles, since the other tables can be fixed and a bit-answer query is equivalent to the enabled phase query by Hadamards on the answer. It does not establish a lower bound for an algorithm tailored to the particular separating oracle.

## Reproduction and limits

These are written mathematical arguments. The checks cover individual identities and finite cases. They do not formalize the full query lower bound or replace the upstream proof.

* [Exact enumeration and witness checks](forrelation_checks.py) · [output](forrelation_checks.log). The direct $N=8$ double sum covers all 65,536 pairs, with 2,816 yes and 16,128 no. It independently recovers $Y=16$ and $R=0$. The script checks the averaging identities, tests both constructions by actual Walsh transforms through $k=17$, and checks the integer counts through $k=256$.
* [Exact gate multiplication](controlled_h.py) · [output](controlled_h.log). Rational arithmetic modulo $z^4+1$ verifies the two blocks including relative phase.
* [Lean checks](Forrelation.lean) · [output](Forrelation.log). These check a one-bit Walsh identity, the two-trial inequalities, the eight-entry thresholds on multiples of four and the integer form of the interpolation bound after clearing denominators. The proof for real probabilities is the inequality above.

```sh
python3 -B forrelation_checks.py
python3 -B controlled_h.py
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Forrelation.lean
```
