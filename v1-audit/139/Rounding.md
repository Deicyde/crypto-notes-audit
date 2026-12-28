# Note 139 · Can rounding lose all of the correlation?

**The published proof passes.** [Lemma 20.2][lemma] needs one bounded signed sum with a positive weighted average. It cannot just round each complex entry to the nearest grid point. A single allowed gate can then lose its entire signal. Even unbiased rounding can give average zero if the same draw is used for a gate and its adjoint. The [paper][round] separates the occurrences. [Lean][convex] implements this by taking convex combinations separately in each factor.

This matters for the [quantum half of Theorem 7.4][use], which feeds [the language lower bound][main]. The tests below are on actual circuits for the conversion lemma. They do not assume these small circuits meet the premise of the subsequent predictor argument.

## A one-gate test at the published precision

Use two copies, so $q=2$, the shrink factor is $r=1/2$ and the grid spacing is $1/256$. The [two-qubit gate][model] gets a classical input $x$ and a constant zero. It keeps $x$, and for $x=1$ rotates the second qubit with first column

$$
(a,b)=\frac{(1024^2-1,\,2048)}{1024^2+1}.
$$

Measure the second qubit. The two biases are $1$ and $g=a^2-b^2$. Append four zero qubits in the [dilation][construction]. There is no advice. In each copy there are two preparations, two copies of classical wires, the gate, their five adjoints, and the output sign. Except for the rotation all the scaled entries are already on the grid.

Let $A,B$ be unbiased adjacent-integer roundings of $128a,128b$. If the adjoint is the transpose of the rounded gate, the second expected bias, after dividing out the common shrink, is

$$
g'=\frac{\mathbb E(A^2-B^2)}{128^2}
   =g-\frac{804259071}{70368878395456}.
$$

This follows from the variance $t(1-t)$ of rounding a number with fractional part $t$. Choose the permitted weights $\varphi(0)=-g'$, $\varphi(1)=1$. The original correlation $\gamma=g-g'$ is positive. With reuse inside each copy and independence between copies, the weighted average is **zero**. With the prescribed independent adjoints the two squares are replaced by products of independent draws. The average is exactly $2^{-22}\gamma^2>0$. The failed average alone would not rule out a good individual draw.

For deterministic nearest rounding, rotate the **first** qubit unconditionally with first column $(23661,23660)/33461$ and second column $(-23660,23661)/33461$. Measure that qubit and take weights $(1/2,-1/2)$. The positive correlation $47321/1119638521$ becomes zero since both positive magnitudes round to $91/256$ after shrinking.

## How much precision guarantees a contraction on every draw?

Here $h$ denotes the number of fractional bits. A matrix with $N$ entries changes by at most $\sqrt{2N}\,2^{-h}$ in Frobenius norm after shrinking. Keeping this at most $1/q$ suffices. The two proofs use different matrix shapes.

| Matrices being rounded | Sufficient $h$ | Used |
|---|---:|---:|
| Actual [paper construction][construction], at most $64\times4$ or its transpose for the dilations, smaller for all other factors | $\log_2 q+5$ | $\log_2 q+7$ |
| [Lean local operators][local] on up to $k$ qubits, size at most $2^k\times2^k$ | $\log_2 q+k+1$ | $\log_2 q+k+1$ |

Both sufficient offsets are sharp for a guarantee over every possible independent rounding with all adjacent choices of positive probability. The paper's larger offset also covers arbitrary six-qubit square matrices under its broader definition of locality.

Take $q=4$, $r=3/4$, $z=(21+20i)/29$, $v$ the uniform unit vector in dimension $n=2^k$, and $D=I+(z-1)vv^*$. This unitary multiplies $v$ by $z$. At grid denominator $4n$, $rD$ has grid coordinates $3nI+3(z-1)J$, with $J$ all ones. Rounding both components upward gives $3nI+3iJ$. Dividing by $4n$ gives eigenvalue $\lambda=(3+3i)/4$ on $v$, with $|\lambda|^2=9/8$. On every coarser dyadic grid the imaginary row sum is at least one and the real row sum is positive.

For the paper take $n=4$ and append a uniform four-qubit environment to $D$. The $64\times4$ isometry consists of sixteen repeats of each row divided by four. At denominator 64 the same rounding gives exactly the previous rounded gate tensored with the uniform environment. The imaginary sum in the uniform direction again reaches at least one on coarser grids.

**The scalar bound itself can fail with one bit less than the sufficient offset.** Start with advice $|00\rangle$, apply a pair of Hadamards as one gate, then 15 of the above dilations on the two live qubits, then the same Hadamard pair. Measure the first qubit. The unrounded output is always zero. The basis state $y=00$ satisfies [Step 2][basis]. At $h=6$, round the 15 gates as above and their adjoints by the conjugate transpose choices. This event has positive probability. The two Hadamard pairs, their adjoints and the sign cost $r^5$ per copy. The two single-qubit preparations of $y$ and their adjoints cost $r^4$ in total. The value on $y$ is

$$
r^4\left[r^5(9/8)^{15}\right]^4=1.17658\ldots>1.
$$

This violates the required pointwise bound for that draw. The published $h=9$ rules it out. The [Lean estimate][norm] and [choice of one signed sum][choice] likewise protect both the norm and the average. For $m$ factors per copy, the [remaining shrink loss][loss] is at worst $4^{-m}$ since $(1-1/q)^q\ge1/4$. Equality holds at $q=2$.

Run `python3 -I -B rounding.py` to reproduce [the log](rounding.log). The [script](rounding.py) uses rational arithmetic, checks the full isometry and rounded Gram matrices, and checks the square example through 64 qubits by the row-sum formula. The general arguments are by hand.

[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L21-L27
[round]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L48-L50
[convex]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Rounding.lean#L81-L92
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L59-L66
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L27-L41
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L10-L17
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L29-L40
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/LocalOperators.lean#L16-L27
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/quantum.tex#L42-L46
[norm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/Rounding.lean#L56-L79
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/ToSignedSum.lean#L18-L32
[loss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Quantum/ToSignedSum.lean#L71-L88
