# Note 220 · What survives the nested projections?

**The 28-system construction preserves the required norm bounds even when its final state loses a matrix inequality used for disjoint sets.** On the state below the final marginal has positive weight outside the entire support of the original marginal, for every sufficiently large repetition count. No finite factor restores the matrix inequality. [Section 7.2][nested] anticipates the problem. It stops using that inequality before applying the inner projectors. Both the printed argument and Lean keep the two norm estimates they actually need.

We followed the same example through the equality tests and normalization. A marginal entropy changes by almost half a bit per repetition in the limit. This is inside the allowed error. The argument cannot rely on that error going to zero just by taking more repetitions at fixed window width.

## A state where the penalty alone is insufficient

Use [the family sizes in Theorem 1.1][headline]. Put $m=2^{20}$, $M=2^m$, $p=1/m$ and $h=H_2(p)$, the binary entropy. Draw an index $i$ uniformly from 1 through $M$. Given $i$, put $a_1,c_1$ in the pure state

$$
u_i=\sqrt{1-p}\,|i\rangle|i,0\rangle+\sqrt p\,|0\rangle|i,1\rangle .
$$

Every spare of $a$ or $c$ and every member of $d$ records $i$ in an orthonormal basis. All systems in $b$ are fixed. A purifying register can also record $i$. All dimensions are finite. Write $a,b,c,d$ for the originals and $B=\{c,d\}$.

The first register erases the index with probability $p$. Consequently $S(a)=m-1+h$, $S(c)=S(cd)=m+h$, and $S(ac)=S(acd)=m$. For each $a$ spare the two directed conditional entropies with the original are $h$ and $pm=1$. For each $c$ spare they are $h$ and zero. All other terms vanish. Thus [the maximum][eps] is $\epsilon=1$ and [the sum][pen] is $\Delta=5+12h$. Since $h<22/m$, we have $10^5\Delta<m=I(c;d)$. The paper's shortcut for poor spares cannot certify this case. Direct substitution gives $\mathrm{ZY}=2+2h$, so the state itself satisfies the theorem.

## Exactly where the matrix bound fails

Take $\eta=2$ and [window half-width][window] $\delta=(\eta-\epsilon)/2=1/2$. For $N$ repetitions write $\Omega$ for the purification and use $J=\{a_1,c_1\}$ in [the published layout][layout]. The joint projector $Q=\Pi_J$ is the support projection. Its nonzero eigenvalue blocks in the input state all have mass $M^{-N}$, one rank-one block per index string. The same is true on the whole first row. All other factors outside the two singletons act as the identity on the input, including the factors on spare indices in [the definition of $\theta$][theta].

Write $\ell=\log_2(m-1)$. For $j$ erasures the absolute differences of the two singleton surprisals from their means are

$$
|j-Np|(m-\ell)\quad\text{and}\quad |j-Np|\ell .
$$

The first test is stricter. Hence $P=\Pi_a\Pi_c$ retains exactly the strings with $|j-Np|\le N/[2(m-\ell)]$. The retained probability $w$ for a binomial variable with parameters $N,p$ tends to one. It is strictly between zero and one for all sufficiently large $N$.

At each fixed index string let $u$ be the corresponding product of the $u_i$. Then $Qu=u$, $\|Pu\|^2=w$ and $QPu=wu$. The actual order gives $\theta=P\Omega$. In the unnormalized marginal, the total weight outside $Q$ is

$$
\operatorname{tr}((1-Q)\theta_J)=w(1-w)>0.
$$

In particular $\theta_J\le C Q\Omega_J Q$ fails for every finite $C$. The [disjoint construction][disjoint] uses this bound with $C=1$. There it is correct. In the 28-system proof the dominated marginal is that of the intermediate vector $\phi$ **before** the two singleton projections. The remaining projections act on just one side of the cut, contracting the sum and maximum of Schmidt coefficients. [Lean's induction][flat] propagates matrix domination only for sets yet to be processed. It preserves flatness for old sets by local contractions. The [eventual spectral windows][rep] and [actual layout][slots] supply its hypotheses.

## Why order matters even at the paper's constants

As a check, leave the outermost projection in place but move $Q$ after the singletons. The vector becomes $w\Omega$. The [gluing step][glue] traces out two copies each of $c,d$, so different index strings become separate blocks. Vectorization gives a superposition of a block and its mirror with amplitude $w^2/M^N$ per string. The largest eigenvalue on $a$ before the factor from gluing is $p^N$, attained by erasing every index. Thus for this order

$$
\|\zeta\|_{\infty,a}^2=w^4 M^{-N}p^N .
$$

Its ratio to the [Lemma 6.1(i) bound][bound] $K^{24}/(r_B r_a)$ is $w^4 2^{N(m-69+2h)}$, growing exponentially. Both orders disturb the input by a norm tending to zero. That fact alone cannot establish the bound.

## What the actual equality tests do

For the paper's [explicit test][test], $C_v$ is proportional to the square of the reduced matrix of a vector first filtered by [the paired projections][tie]. The filter ends with $\Pi_{v_1}$ on the original. Thus $C_v\Pi_{v_1}=C_v$ and the product $C$ satisfies $CP=C$. The two orders here give $C\Omega$ and $wC\Omega$. Their glued vectors differ by $w^2$ and their normalized outputs coincide. We use the explicit operators for this computation, without assuming that every abstract test in Lean has that support.

For a given flag string of weight $j$, set $q_j=p^j(1-p)^{N-j}$. In each of the $a,c$ tests, the joint spectrum of the original and its partner is $M^{-N}q_j$ on that string. The partner is uniform. The joint window uses the weaker of the two singleton tests above. Pairs consisting only of spares are already flat. In the reduced matrix for each family the flag strings are diagonal because the other original distinguishes them at fixed index string. The retained spares distinguish the indices. Thus on the common accepted strings each test multiplies amplitudes by $q_j^2$ up to one overall scalar, and the $b,d$ tests add only scalars. Squaring the resulting amplitudes gives probability proportional to $q_j^9$ **per string**. Gluing keeps this law on one side since every index block has the same weight and the mirror vectors for distinct indices are orthogonal.

The [output marginal][output] on $a$ records the flags and a uniform index at every unerased position. Its entropy divided by $N$ tends to

$$
H_2(x)+(1-x)m,\qquad x=p-\frac1{2(m-\ell)}.
$$

Indeed, the weights for successive counts $\binom Nj q_j^9$ have ratio at most $3m/(m-1)^9$ on the retained interval, since $x>1/(3m)$. The count therefore stays within bounded mean distance of the first allowed count $\lceil Nx\rceil$. Its own entropy is at most $\log_2(N+1)$. Given the count the flags are uniform, and $N^{-1}\log_2\binom Nj$ tends to $H_2(x)$ when $j/N\to x$.

Subtracting $S(a)$ gives $1/2-D_2(x\Vert p)$, where $D_2$ is binary relative entropy in bits. The increase lies strictly between $1/2-2/m$ and $1/2$ since $0<D_2(x\Vert p)<-\log_2(1-p)<2/m$. This checks one actual output at fixed parameters. The theorem allows error $\lambda=708\eta$ and asks for existence. It does not promise exact marginal recovery or require this choice of output.

## Verification and limits

[Blocks.lean](Blocks.lean) checks both orders, the separating quadratic form and the support implication for a masked linear map in the plane of the kept and rejected components. Use Lean 4.34.1 with Mathlib on `LEAN_PATH` and compare with [Blocks.log](Blocks.log). [windows.py](windows.py) checks all 256 flag strings for $N=m=8$ and uses integer bounds for the spectral cutoffs and exact relative weights at larger sizes, including $m=2^{20}$. Only the printed entropy differences are rounded. The large tensor products were not materialized. The reduction to blocks and the limit are written arguments. We did not rebuild the upstream proof.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Blocks.lean | diff -u Blocks.log -
python3 -B windows.py | diff -u windows.log -
~~~

[nested]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L96-L98
[headline]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L28-L36
[eps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/sample.tex#L34-L38
[pen]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L63-L87
[window]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/norms.tex#L84-L100
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L83-L98
[theta]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L11-L22
[disjoint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L74-L85
[flat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Typical.lean#L68-L91
[rep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Repetition.lean#L64-L88
[slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L14-L28
[glue]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L24-L36
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L40-L47
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/equality.tex#L49-L57
[tie]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/norms.tex#L101-L105
[output]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L145-L151
