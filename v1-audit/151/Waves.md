# Note 151 · Can the cyclic filter lose the middle jump?

**No.** We obtained [Lemma 8.2][paper] independently with $\beta=1/\cos(\pi/256)$. A single frequency can cancel exactly, even for strict majority. The [Lean proof][layers] keeps the full layer sequence, including the frequencies near $-1$ that matter when comparing layers two apart.

## The finite filter in Lean

Write the dimension as $2r$, with $r\ge1$, and $C=\binom{2r}r$. The [jump hypothesis][jump] compares **every** input on layer $r-1$ with **every** input on layer $r+1$. Both layers are nonempty. Thus the Boolean function is constant on each, with opposite answers. Their sizes are equal and at least $C/2$. For a pointwise $1/3$ approximation $\phi$ in $[0,1]$, the two sums differ by at least $C/6$. No symmetry of $\phi$ is required.

Lean places the layer sums on a cycle of length $10^6(r+1)$. This exceeds $2r+2$, so the [shifted indices][layers] cannot collide. The [window][window] averages $r+1$ distinct slow characters. Its squared Euclidean norm is $10^6$ by unnormalized [Parseval][parseval]. Multiplication by the window averages frequency translates. If a frequency changes by at least $2/25000$ in two steps, each translate still changes by at least $1/25000$, by the triangle inequality. This checks the same cutoff near both $1$ and $-1$. The cost in the bound on the change of the layer sums is at most $(2\cdot1000+1)C/25000<C/12$, apart from the fast frequencies.

## A separate proof using only one parity class

Put $B=r+1$ and $N=128B$. Let $g(j)$ sum $\phi$ over inputs for which $|x|-r+1$ is even and $(|x|-r+1)/2=j\pmod N$. Again the layers cannot collide. In particular $|g(1)-g(0)|\ge C/6$.

Use convolution averaged over the cycle. Put $D_a(j)=\sum_{|t|\le a}\exp(2\pi itj/N)$ and $K=D_{2B}D_B/(2B+1)$. Its Fourier multiplier counts pairs of frequencies with a given sum and divides by $2B+1$. It lies in $[0,1]$, equals one for $|t|\le B$ and vanishes for $|t|>3B$, using centered representatives.

For the unit shift difference $\Delta$, orthogonality gives $\mathbb E|D_a|^2=2a+1$ and $\mathbb E|\Delta D_a|^2\le(2\pi/N)^2(2a+1)a(a+1)/3$. Apply Cauchy–Schwarz to the two terms of the product difference. Since $B\ge2$,

$$
\mathbb E|\Delta K|
\le \frac{2\pi}{N}\sqrt{\frac{4B+1}{2B+1}}
\left(\sqrt{\frac{2B(2B+1)}3}+\sqrt{\frac{B(B+1)}3}\right)
< \frac{2(16/5)}{128}\frac32\left(\frac43+\frac34\right)=\frac5{32}.
$$

Subtract $C/2$ from $g$ before convolving with $\Delta K$, whose mean is zero. Since $0\le g\le C$, the filtered difference is below $5C/64<C/12$. Hence the residual $g-K*g$ changes by more than $C/12$. By Fourier inversion its change is at most twice the largest **unnormalized** transform of $g$ at $|t|>B$. Indeed, inversion divides by $N$, each shift factor has magnitude at most two and each remaining multiplier is at most one.

For such a frequency write $z=\exp(-\pi it/N)$. Its transform is the average of $\sum_x\phi(x)z^{|x|-r+1}$ and the same sum with $-z$. This projects onto exactly the required parity. In either sum every Fourier character of the cube contributes a product of $2r$ factors of magnitudes $|1\pm z|$, each at most $2\cos(\pi/256)$ because $B<|t|\le N/2$. Thus

$$
C/24 < \|\widehat\phi\|_1\, 4^r\cos(\pi/256)^{2r}.
$$

Using $C\ge4^r/(2r+1)$ proves the claim. Also $\sin(\pi/256)\ge1/128$ by concavity, so this estimate implies the [numerical inequality used in Lean][wavebound].

## A frequency that really cancels

Take strict majority on 34 bits. For each residue $i$ modulo six, count all inputs $A_i$ and accepting inputs $H_i$ of that weight residue. Set $M_i=2\max(H_i,H_{i+3})$ with indices modulo six. On that residue take

$$
\phi(x)=\frac{2f(x)+(M_i-2H_i)/A_i}{3}.
$$

The [exact counts](waves.log) give $0\le M_i-2H_i\le A_i$, so this is an admissible approximation. Opposite residues have the same mass $M_i/3$. At $t=N/3$ the $z$ sum vanishes since $z^3=-1$. The projected transform is $-284474124+(1850007082/3)z$, which is nonzero. Keeping both signs is essential to that identity. Lean instead [bounds every fast character directly][character].

The [quadratic cost of parity leaves][cost] feeds the [restriction bound][restrict], then the [comparison with shrinkage][compare] and finally [Theorem 1.2][main]. Neither proof needs one preselected frequency to see the jump.

Run `python3 -I -B waves.py | diff -u waves.log -` for the [checker](waves.py). It verifies the cancellation, rational bounds, layer indexing and 1,073,152 filter multipliers for $1\le r\le128$. The proof for arbitrary dimensions is written. This check did not recompile Lean.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/reduction.tex#L26-L37
[jump]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Definitions/Functions.lean#L52-L54
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves/Waves.lean#L63-L91
[window]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves/Bernstein.lean#L72-L109
[parseval]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves/Bernstein.lean#L26-L53
[wavebound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves/Waves.lean#L116-L133
[character]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves/Waves.lean#L20-L52
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityLeaves.lean#L58-L78
[restrict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions/Survival.lean#L28-L46
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L35-L55
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L135-L141
