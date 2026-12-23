# Note 165 · A sharp count of the exceptional lengths

A verifier whose words are too short to hold its deadline can still recognize **exactly the final admissible step**. Here is how often that can happen for the [separate-array statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L46). This sharpens the [general upper bound](Deadlines.md#a-general-prohibition-on-late-first-acceptance).

Fix the exponent $d=2$, width multiplier $c=1$ and certificate constant $C=1$. The verifier receives the time and the array length modulo the address count $W$. It must return the correct verdict at **every integer deadline** from $n$ to $N=n^2$, where $n$ is the number of original input words. Put $L=\log^*n$, $\ell=L+1$, $W=2^{\lfloor\log_2n\rfloor+1}$ and $A=W\ell$. Call a length exceptional for a source if on at least one input it first accepts in $(A,N]$.

**One fixed source and one fixed verifier are simultaneously optimal at all sufficiently large lengths.** Through $X$ the number of exceptional lengths for this pair is

$$
\tfrac12 (\log^* X)^2+O(\log^* X).
$$

The leading constant is an upper bound even if the certificate constant can be any fixed natural number. With the same width the in-memory interface has no sufficiently large exceptions. In both cases the actual speedup theorem asks for *some* width. Requiring arguments to fit rules out width one outright at these deadlines.

## The exact list

Put $T_0=1$, $T_{i+1}=2^{T_i}$. For each $L\ge5$ take $j=T_{L-1}/2$, $p=2^j$, $T=T_L=p^2$. Consider

$$
n=p+h,\quad 1\le h\le L,\quad W=2p,\quad N=T+hW+h^2.
$$

These all have level $L$. There is at most one exclusion per level. Set $g=(-p/2)\bmod\ell$, using a residue in $[0,\ell-1]$. Exclude $h=g$ if

$$
g^2\le L\lceil g^2/\ell\rceil.
$$

If $g=0$ no candidate has that offset. All retained lengths admit first acceptance exactly at $N$ using the same programs. All excluded lengths are impossible even for first acceptance *anywhere* in $(A,N]$ when $C=1$. Outside this list the general prohibition applies for all sufficiently large $n$.

To see the last point, a late first acceptance requires $0<n^2-T\le W\ell$ by the general bound, independently of $C$. Then $h=n-p\le2\ell$ since $W\le2n$. This forces $p<n<2p$, hence $W=2p$ and $hW+h^2\le W\ell$, giving $1\le h\le L$. Summing $L$ and $L-1$ over complete levels gives the stated count. The partial last level changes it by at most $\log^*X$.

## Why a single endpoint test suffices

The two observations available are $t\bmod W$ and $m(t)\bmod W$ where $m(t)=\lceil t/\log^*t\rceil$. The latter is recovered by subtracting $n+3$ from the length instruction. At $t=N$ these residues are $z=h^2$ and

$$
M=\left\lceil\frac{rW+z}{\ell}\right\rceil,
\qquad r=(p/2+h)\bmod\ell.
$$

Here $0<M<W$ since $W$ is much larger than $\ell^2$. The formula follows by removing the whole multiples of $W\ell$ from $N$. Among the deadlines in $(T,N]$, **only $N$** has both residues. Any earlier one with the time residue would have to be $N-iW$ for $1\le i\le h<\ell$. Its certificate length differs by an integer between $\lfloor iW/\ell\rfloor$ and $\lceil iW/\ell\rceil$, strictly between zero and $W$.

For each earlier deadline $n\le t\le T$, the observation
$$
R=(L m(t)-t)\bmod W
$$
is in $[0,L-1]$. For the endpoint let $e=\ell M-rW-z\in[0,L]$. Then $R=(e-M)\bmod W$.

* If $r\ne0$, then $W/\ell\le M\le W-W/\ell+\ell$, so $R\ge L$. Here and below $W>8\ell^2$, immediate at $L=5$ and preserved by the tower recurrence.
* If $r=0$, then $h=g$ and $M=\lceil z/\ell\rceil$. The residue $R=(LM-z)\bmod W$ is at least $L$ exactly when $LM<z$. If $LM\ge z$, then $0\le LM-z\le L-1$ since $M\ge1$.

Thus at any retained length the verifier tests equality with the two endpoint residues and accepts precisely at $N$. At an excluded length the earlier deadline $t'=LW+z$ satisfies $n\le t'\le A<T$ and $m(t')=W+M$, since $LM-z\in[0,L-1]$. The certificate is at least $W$ words long at both deadlines. The [identical observations argument](Deadlines.md#what-can-be-observed) forces agreement for **every** verifier at $t'$ and $N$. First acceptance in $(A,N]$ is therefore impossible. This last implication uses the universal time guarantee over all certificates and tests.

## Uniform implementation

[The two instruction lists](endpoints.py) use only [ordinary RAM operations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L14-L62). Neither reads any entry of the original data. Both reject unselected lengths.

1. Reject $n<16$ by dividing by the constant 16 and testing for zero. Even if the constant wraps, division by zero gives zero. Count shifts to find $j=\lfloor\log_2 n\rfloor$ and form $p=2^j$. Starting at 1, iterate $b\mapsto2^b$ until reaching $2j$ or overshooting. An overflowing shift gives zero and constitutes an overshoot because $2j$ fits. If equality takes $a$ iterations, set $L=a+1$ and require $L\ge5$ and $1\le h=n-p\le L$.
2. With $p=q\ell+b$, compute $M=2rq+\lceil(2rb+z)/\ell\rceil$. The first term is below $W$, the small numerator plus $L$ is below $4\ell^2$, and the sum is below $W$. In the $r=0$ branch test $LM<z$. This avoids any need for $W$ itself to fit in the narrow word.
3. The verifier uses the two comparisons above and ignores the certificate and test contents. It takes $O(\log n)$ instructions. This is $O(m(t))$ throughout the range by $t\ge n$ and $\log^* t\le 1+\log_2 t$. One fixed $K$ suffices for all inputs.
4. The source has multiplier two. It computes $N=n^2$ and delays its only print of 1 until exactly step $N$, then falls off the end. Two setup instructions initialize an elapsed counter to 2 and a tick to 3. Each prefix instruction becomes a triple that increments elapsed, executes a no-op and carries out that instruction. Jumps target the start of a triple. At the end of a selected prefix the elapsed count $s$ is exact. There are fewer than $200(j+1)$ pre-tripling instructions, by counting the shift loop and at most $j$ tower iterations. Thus $N-s-10>3$ already at $j=32768$. Five instructions obtain $q'$, $b'$ from $N-s-10=3q'+b'$, $0\le b'<3$. A decrement loop takes $3q'-1$ steps and the exit paths take $6+b'$ steps including the print. The total is $s+5+3q'-1+6+b'=N$.

## Reproduction

Run `python3 -B endpoints.py` and `python3 -B residues.py`. The [instruction replay](endpoints.log) checks all five offsets at the first actual level and the first out-of-range offset. It uses virtual arrays and accelerates only the counted loop. It also checks the three exit paths separately. The [independent arithmetic check](residues.py) varies every possible residue of $T/W$ at synthetic level changes, searching for earlier matching observations at 75,600 endpoints. For actual levels 5 through 256 it computes the offsets by modular exponentiation, obtaining [32,713 retained and 173 excluded](residues.log). For a large exponent modulo a composite $m$, replacing the exponent by its residue modulo $\varphi(m)$ plus $\varphi(m)$ is valid here. Both exponents kill the power-of-two part of $m$, and Euler's theorem handles its odd part. All exponent reductions in the script start above the required power-of-two valuation.

This is a written proof with finite checks. The [Lean checks](Review.md) concern the repaired existential statements.
