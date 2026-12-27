# Note 207 · The plotted cosine can underestimate the next optimum

**The [figure caption][fig] describes the curve as the factor by which each bit shrinks the best correlation.** At the marked frequency $1/3$ with $D=4$, the best cubic retains about **98.78%** of its correlation from three to four bits. The plotted factor is about **96.59%**. It fails even as an upper bound on the fraction retained. From one to two bits the optimum retains only **86.60%**.

**Theorems 1.1 and 3.1 survive.** The curve gives the exact exponential rate. The [paper][theorem] and [Lean][statement] bound the optimum at each length against a common exponential envelope. The [proof][copies] takes disjoint copies of one fixed polynomial. It never assumes that the optimum at the next length is obtained by appending a bit to an optimizer.

## Four bits suffice

Fix a power of two $D\ge4$. Write $M_n$ for the [best correlation][definition] at degree at most $D-1$, frequency $1/3$, and $B=\cos(\pi/(3D))$ for the [plotted factor][third]. For any Boolean function, sum its signs $(-1)^{P(x)}$ separately on the three weight classes modulo three. If the sums are $a,b,c$, its squared correlation times $4^n$ is

$$
 H(a,b,c)=a^2+b^2+c^2-ab-bc-ca.
$$

The sum in each class is bounded in absolute value by the class size. Maximizing $H$ on the resulting box reduces to corners by strict convexity in each coordinate. At a corner one can give a largest class the opposite sign to the other two. This maximizes $H$, since the only positive pairwise product then has the smallest possible magnitude.

| Bits | Class sizes in residue order | Weights on which the output is one | Best squared correlation for $D=4$ |
|---:|---|---|---:|
| 1 | 1, 1, 0 | 1 | $3/4$ |
| 2 | 1, 2, 1 | 1 | $9/16$ |
| 3 | 2, 3, 3 | 1 | $31/64$ |
| 4 | 5, 5, 6 | 2 | $121/256$ |

The first two witnesses are parity. Write $\sigma_j$ for the sum modulo two of all square-free monomials of degree $j$. The last two are $\sigma_1+\sigma_3$ and $\sigma_2+\sigma_3$, by [evaluating the binomial coefficients][sigma]. All four reach the unrestricted upper bound. In fact both three-bit restrictions of the four-bit winner are optimal, picking weights two and one respectively.

$$
 \left(\frac{M_2}{M_1}\right)^2=\frac34
 < B^2=\frac{2+\sqrt3}{4}
 <\frac{121}{124}=\left(\frac{M_4}{M_3}\right)^2 .
$$

The fourth point still obeys $M_4\le B^4$. The [earlier degree comparison](README.md) varies the degree at fixed length. Here the allowed degree stays fixed.

## The exact pattern up to length D

Let $D=2^k$. For steps ending at $1\le n\le D$, the retained fraction $M_n/M_{n-1}$ exceeds $B$ precisely in these cases.

| Step ends at | Above the curve exactly when |
|---|---|
| Even $n$ | $n\ge k+2$ |
| Odd $n$ | $n\ge 2k+1$ |

Thus the first step above the curve ends at the smallest even integer at least $k+2$. The number of changes of side is unbounded as $D$ grows.

To verify this, put $N=2^n$. With $e=(-1)^n$ and $m=(N-e)/3$, the three class sizes are $m+e,m,m$ starting with the exceptional class $-n\bmod3$. This follows by expanding $(1+\omega)^n=(-1)^n\omega^{-n}$ for $\omega=\exp(2\pi i/3)$. The unrestricted optimum $U_n$ therefore satisfies

$$
 9N^2 U_n^2=
 \begin{cases}
 (2N+1)^2 & n\text{ even},\\
 4N^2+2N+7 & n\text{ odd}.
 \end{cases}
$$

For $n<D$ every truth table is permitted. For $n=D$ the unique largest class has even size $m+1$. Its indicator lacks the degree-$n$ monomial, whose coefficient is the parity of the entire table. Hence $M_n=U_n$ throughout this range. Dividing consecutive terms gives

$$
 1-\left(\frac{M_n}{M_{n-1}}\right)^2=
 \begin{cases}
 27/(4N^2+4N+28) & n\text{ even},\\
 3(2N-1)/(4(N+1)^2) & n\text{ odd}.
 \end{cases}
$$

Compare with $1/D^2\le1-B^2<10/(9D^2)$, by concavity of sine up to $\pi/6$, $\sin t\le t$ and $\pi^2<10$.

* For even $n$, when $N\le2D$ the denominator is below $20D^2$. When $N\ge4D$ it exceeds $64D^2$.
* For odd $n$, the first step has loss $1/4$. For $N\ge4$ the loss lies between $21/(25N)$ and $3/(2N)$. Compare $N\le D^2/2$ and $N\ge2D^2$.

These cases exhaust the relevant powers of two.

## The effect persists when the degree constraint binds

For $D\ge32$ and

$$
 D+2\le n\le D^2/(8\log D)
$$

with natural logarithm, **$M_n>B M_{n-1}$ at every step in this interval**. Neither endpoint permits an unrestricted winner. At odd lengths above $D$ the two largest classes have odd size, so either winning indicator has full degree. At even lengths above $D$ restricting the winning indicator to one bit fixed to zero gives an odd-sized class in one fewer dimension. This forces degree at least the length minus one. Complementation leaves these degree tests unchanged.

Use the [central interval construction][center] to imitate a winning indicator at length $n$. For each weight residue modulo $D$ pick its representative in $((n-D)/2,(n+D)/2]$ and answer for that representative. This is [one polynomial of degree below $D$][count]. Disagreement has probability at most $2\exp(-D^2/(2n))$ by the binomial tail bound. Changing a sign costs at most twice its probability in correlation, so $M_n\ge U_n-4/D^4$.

The formulas above give $2/3\le U_j\le2/3+2^{-j}$. Hence

$$
 M_{n-1}-M_n\le U_{n-1}-M_n
 \le 2^{1-n}+4/D^4 < 1/(3D^2)
 \le (1-B)U_{n-1}.
$$

The last inequality uses $1-B\ge(1-B^2)/2$. This even gives $M_n>B U_{n-1}$. At $D=1024$, a single periodic witness on 16,384 bits beats the plotted fraction of the unrestricted 16,383-bit optimum. The checker verifies this directly with integer binomial sums.

## What the curve measures exactly

For **all** lengths, fixing the last bit preserves the degree bound. The triangle inequality for the two conditional complex sums gives $M_n\le M_{n-1}$. This is strict. At every positive length two class sizes are odd and one is even, hence every attainable $H$ is odd. At length zero $H=1$. Equality would require the new maximizing $H$ to be four times the previous one.

In fact no finite interval has exactly the plotted exponential ratio at this frequency. Every squared ratio is rational. Set $x=4B^2-2=2\cos(2\pi/(3D))$ and $g(X)=X^2-2$. Doubling angles gives $g^{\circ(k-1)}(x)=1$. The polynomial $g^{\circ(k-1)}(X)-1$ is even and irreducible over the rationals. After replacing $X$ by $X+1$ it is monic, reduces to a pure power of $X$ modulo two, and has constant term $-2$ since $g(1)=g(-1)=-1$. Apply Eisenstein's criterion at two. Thus $-x$ is a conjugate of $x$. If $B^{2t}=((2+x)/4)^t$ were rational for any positive integer $t$, replacing $x$ by $-x$ would preserve its value, which is impossible.

The [actual two-sided bound][main] yields

$$
 (2/\pi)B^n\le M_n\le B^n,\qquad
 \lim_{n\to\infty}M_n^{1/n}=B.
$$

A precise caption would say “The exponential rate of the best correlation, for $D=4$.” This reading fits the proof. Nothing here requires the consecutive ratios themselves to converge.

## Reproduction and scope

A [second enumeration](cubic.py) builds the truth table of every cubic through four bits by changing one monomial at a time. It obtains the [same optima and numbers of maximizers](cubic.log) without the parity-based counting method.

[Arch.lean](Arch.lean) checks the three- and four-bit upper bounds for all integer sign sums in their boxes, computes the witness signs by binomial sums and proves the strict cosine comparison. The application of those boxes to the original definitions and the all-length arguments are written proofs. We used Lean 4.34.1 with Mathlib on the search path. See the [Lean output](kernel.log).

[arch.py](arch.py) counts every degree-at-most-three truth table through five bits by tracking the parities of the forbidden monomial coefficients and the three sign sums. It also independently updates the class sizes one bit at a time, checks every step through $n=D$ for powers of two from 4 through 1024, and checks four larger constrained examples. See the [finite results](finite.log).

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Arch.lean | diff -u kernel.log -
python3 -B arch.py | diff -u finite.log -
python3 -B cubic.py | diff -u cubic.log -
~~~

[fig]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L13-L28
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/waves.tex#L5-L11
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L102-L109
[copies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/EveryFrequency.lean#L106-L123
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Definitions.lean#L45-L53
[third]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/Three.lean#L17-L29
[sigma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/digit.tex#L3-L5
[center]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/Three.lean#L196-L210
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L79-L83
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L24-L31
