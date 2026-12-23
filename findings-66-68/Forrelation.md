# Finding 66 · Which lengths does Forrelation cover?

**An omitted length convention can change the classical lower bound at infinitely many sizes.** We give two explicit rules for extending the problem. Under one rule, every promised input has answer no throughout infinitely many intervals of lengths. Under the other, the original circuit and polynomial lower bounds transfer to every sufficiently large length. Both rules retain a two-query quantum algorithm. Neither is specified upstream.

The [overview](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/README.md#L5) says “For lists of any length” when discussing the quantum upper bound. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/intro.tex#L7-L9) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L21-L42) take $N=2^k$. That restriction is sufficient for the oracle separation. The issue concerns the scope of the overview. We find no failure of the stated theorems. The [separate query analysis](Queries.md) determines the exact number of calls required on the original domain.

## The domain and its boundary

Both extensions below use positive list lengths $n\ge 1$. In this table the query count is for the arbitrary-state phase model. At four entries the [numbered gates](Gates.md) require two queries.

Let $W_{ij}=(-1)^{i\cdot j}$ for $k$-bit strings, $H_N=W/\sqrt N$, and $F_N(x,y)=x^\top H_N y/N$. Yes means $F_N\ge3/5$. No means $|F_N|\le1/100$. Inputs outside those sets impose no requirement.

| Entries per list | Yes possible? | No possible? | Minimum calls at error at most $1/3$ |
|---:|:---:|:---:|---:|
| 1 | Yes | No | 0 |
| 2 | Yes | No | 0 |
| 4 | Yes | Yes | 1 |
| Every power of two from 8 onward | Yes | Yes | 2 |

At length one the only scores are $\pm1$. At length two $W_2 y$ has a single nonzero coordinate equal to $\pm2$, so the scores are $\pm1/\sqrt2$. For length four let $b=(1,1,1,-1)$. Then $H_4 b=b$ and $F_4(b,b)=1$. Flipping two signs of the first list gives zero. Since $H_{mn}=H_m\otimes H_n$ in binary index order, scores of tensor pairs multiply. Tensor either witness with additional copies of $(b,b)$, appending a length-two all-ones pair of score $1/\sqrt2$ for odd $k$. This realizes both answers at every $k\ge2$.

The [circuit theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L31-L40) requires, for each prime $p$ and sufficiently large $N$, depth bound $h\ge1$ and size bound $s\ge4$,

$$
\log_2 s\ge \frac{1}{C_p}\left(\frac{N}{(\log_2 N)^2}\right)^{1/(6h)}
$$

for any solving $\mathrm{AC}^0[p]$ circuit. The [probabilistic degree bounds](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L56-L66) are $\Omega(N^{1/8})$ uniformly over fields and $\Omega_p(N^{1/6}/(\log N)^{1/3})$ modulo a prime. The small one-sided cases do not enter these eventual statements.

## Extension A · Filling missing entries with plus signs

Keep powers of two unchanged. At any other positive length $n$, append $+1$ entries to each list up to the next power of two and use the original promise there.

**For every power of two $M\ge2048$ and every $n=M+r$ with $1\le r\le M/64$, this extension has no yes inputs and has at least one no input.** In particular, this is a whole interval immediately above each such $M$.

Write the completed lists of length $2M$ as $(X,U)$ and $(Y,V)$. In the second halves write $U=\mathbf1+u$ and $V=\mathbf1+v$. Each perturbation is supported on the first $r$ positions and has norm at most $2\sqrt r$. With $H=H_M$ the block form of the Walsh matrix gives

$$
2\sqrt2\, M F_{2M}=X^\top HY+X^\top HV+U^\top HY-U^\top HV .
$$

The first term is at most $M$ by orthogonality. Since $H\mathbf1=\sqrt M\,e_0$, the terms involving only the unperturbed suffixes contribute $\sqrt M(X_0+Y_0-1)\le\sqrt M$. The terms $X^\top Hv+u^\top HY$ are at most $4\sqrt{Mr}$ by Cauchy–Schwarz. The remaining terms $-u^\top H\mathbf1-\mathbf1^\top Hv$ are at most $4\sqrt M$, and $-u^\top Hv\le4r$. Therefore

$$
F_{2M}\le\frac{1+4\sqrt{r/M}+4r/M+5/\sqrt M}{2\sqrt2}
\le\frac{27}{32\sqrt2}<\frac35,
$$

using $\sqrt M\ge40$. For an actual no input set $U=V=\mathbf1$, choose $X$ to be row $s\ne0$ of the unnormalized Walsh matrix, and take $Y$ all ones except $Y_s=-1$. Then $X^\top HY=-\sqrt M$ while $X_0=Y_0=1$, giving score zero.

A constant rejection circuit and the zero polynomial solve this extension throughout those intervals, as does a zero-query algorithm. Thus **no divergent lower bound valid at every sufficiently large length** can hold for its minimum circuit size at fixed depth or its probabilistic degree. The full family is still hard for constant-depth polynomial-size circuits, since all the original powers of two remain in it.

## Extension B · Copying from the second quarter

Again leave powers of two unchanged. Otherwise let $P=4M$ be the next power of two, so $2M<n<4M$. Keep the existing entries. For every missing index $i\ge n$ of either list, copy the entry at zero-based index $M+(i\bmod M)$ of that same list. This uses only positions already present.

Take a hard pair $x,y$ of length $M$ and set

$$
a=(1,-1,-1,-1),\qquad b=(-1,1,1,1).
$$

Here $H_4 b=a$, giving $F_4(a,b)=1$. Supply the length-$n$ prefixes of $a\otimes x$ and $b\otimes y$. In each list the last three quarters are identical, so the copying rule reconstructs both full tensors. Their score is exactly $F_M(x,y)$.

This embeds the entire hard promise by substituting single input literals. A circuit for the extension becomes a circuit on the original hard inputs with the same depth and size bounds by redirecting wires and using [free negations at gate arguments](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L105-L123). A direct output literal can use one gate within $h\ge1$, $s\ge4$. For [probabilistic polynomials](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L44-L52), substitution of a bit or its complement $1-X_i$ cannot increase degree over any field. Applying the substitution to each sampled polynomial preserves the pointwise success probability.

Since $M\ge n/4$ and $\log_2 M\le\log_2 n$, the displayed circuit bound and both degree bounds hold with $n$ in place of $N$ and adjusted constants. The loss from the factor four is bounded uniformly in $h\ge1$. The [two-query bound](Queries.md) is also exact for this extension once $M\ge8$. Otherwise a one-query solver on the prefixes would solve the hard pair with a single call by computing the source address and applying the known sign change on enabled branches.

## Why the upper bound and the oracle theorem survive

For either extension, a query to the completed list costs one query to the supplied list. Keep the requested padded address in workspace, compute the source address into a fresh register, query it, then undo the address computation. For a constant plus entry use a valid dummy address with the [phase enable bit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Queries.lean#L27-L28) off. For copied entries use the indicated source index. Retaining the original address makes this reversible even when several indices have the same source. The procedure preserves superpositions over both lists and never needs a second oracle call to undo a sign.

The [oracle construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L14-L40) uses strings of length $k+1$ to select a list and one of $2^k$ entries. On words of length $k$, language membership means that table is a yes input. No non-power-of-two table occurs. Under the all-tables-promised condition, words of lengths zero and one must be accepted. Every pattern of answers at later lengths can be realized by independently taking the appropriate witnesses above and forming `oracleOf`. That freedom alone does not give a separating oracle.

The proof uses [eventual hardness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L47-L60) to force an error by each shallow machine beyond any finite prefix. The [simultaneous choice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L74-L97) needs at least one promised table at each small length and uses yes witnesses there. The [conclusion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle.lean#L20-L39) obtains a single oracle and language working across all primes. The two forced initial answers and the behavior of the hypothetical extensions leave this argument intact.

**Suggested edit.** Say “for lists of any power-of-two length” in the overview.

## Checks

[Python](forrelation_checks.py) · [output](forrelation_checks.log) · [Lean](Forrelation.lean) · [output](Forrelation.log). The Python check enumerates both promise sets through length eight, verifies the copying construction on every pair at $M=1,2,4$ and tests the zero witnesses through $M=2^{17}$. Lean checks the numerical gap and the four-entry tensor identity. The arguments for arbitrary lengths and their consequences for theorems are written proofs. [Commands and separate query checks](Queries.md#reproduction-and-limits).
