# Note 220 · Can measuring the originals replace the second sample?

**The measurement argument works on some genuinely quantum inputs, but its loss can exceed the entire penalty budget even after arbitrarily many repetitions.** We derived a sharp bound on how much a local channel can increase the [Zhang–Yeung expression][definition]. It independently verifies [Theorem 1.1][paper] on a family of pure 28-qubit states in which all 378 pairs are entangled and the penalty is positive and tends to zero. We then tested the bound on the paper's hidden coin. The obstruction persists for collective measurements on repetitions of one original. The [actual proof][proof] constructs a second sample without this step. We found no refutation.

## How much does a measurement cost?

Write $A,B,C,D$ for the originals and $F$ for their Zhang–Yeung expression. Apply any local channel $C\to C'$ and write

$$
l(X)=I(C;X)-I(C';X).
$$

Represent the channel by an isometry into $C'R$ followed by discarding $R$. Then $l(X)=I(R;X\mid C')$, so it is nonnegative and increases under inclusion of $X$ by [strong subadditivity][ssa]. Expanding the [six terms][six] gives

$$
\begin{aligned}
F'-F
&=3l(A)+l(B)+3l(D)-4l(AD)-l(BD)\\
&=2l(D)-3[l(AD)-l(A)]-[l(BD)-l(B)]-[l(AD)-l(D)]\\
&\le 2l(D).
\end{aligned}
$$

The factor two is sharp for this change. Put the same fair classical bit on all 28 systems and erase $C$. Then $F$ rises from zero to two and $I(C;D)$ falls from one to zero.

Measure $C,D$ with fixed local measurements, without communication or shared randomness, obtaining $Z,W$. Apply the bound twice by symmetry. In the resulting state $Z,W$ are classical even if $A,B$ are entangled. Given the two outcomes, append a system $E$ in the conditional state of $A$, independently of $AB$. The marginal on $EZW$ agrees with that on $AZW$ and $I(AB;E\mid ZW)=0$. The [five-system identity][five] gives $F(A,B,Z,W)\ge0$. Therefore

$$
F(A,B,C,D)+2[I(C;D)-I(Z;W)]\ge0. \tag{1}
$$

**How a spare helps.** For a rank-one measurement of $C$, purify $CD$ with a system $P$ containing the chosen spare $Y$. Given the outcome, $DP$ is pure. Hence $S(D\mid Z)=S(P\mid Z)$ and

$$
l(D)=S(C)-I(Z;P)\le S(C)-I(Z;Y).
$$

If the measurement is in an orthonormal basis and measuring $Y$ gives $Z'$, this is at most $H(Z\mid Z')$. Indeed $S(C)\le H(Z)$ by dephasing and $I(Z;Y)\ge I(Z;Z')$ by data processing. Apply the same argument to $D$ after measuring $C$. Its marginal with its own spare is unchanged. Thus two directly measurable conditional entropies suffice whenever twice their sum fits the penalty budget. The rest of the state is unrestricted.

## A coherent input with no separable pair

Use the [six, six, eight and eight sites][families]. For an integer $L\ge14$ put $r=2^{-L}$ and choose the local overlaps

$$
q_a=r,\qquad q_b=1-r^4,\qquad q_c=r^2,\qquad q_d=r^2/2.
$$

At a site of label $j$ let $v_j=q_j|0\rangle+\sqrt{1-q_j^2}|1\rangle$. Take the normalized sum of the all-zero vector and the product of these 28 unit vectors. Let $g$ be the product of all 28 overlaps, so the squared normalizing denominator is $2(1+g)$.

For a subset with overlap product $x$, the two possible nonzero eigenvalues are $(1\pm t)/2$ where $t=(x+g/x)/(1+g)$. This follows by adding and subtracting the two local product vectors. For a pair, change each local basis by an invertible real transformation taking $|0\rangle,v_j$ to distinct coordinate vectors. In these coordinates the partial transpose has a block with diagonal zero and off-diagonal $(g/x)/(2(1+g))>0$. This change acts by congruence on the partial transpose, so its negative direction proves entanglement before the change as well. The pair cannot commute with the tensor product of its first marginal and the identity. That marginal has distinct eigenvalues, so commutation would give a classical block decomposition and separability.

Here the obvious two positive contributions do not suffice. In fact,

$$
I(A;B)+10^5\Delta<I(C;D).
$$

For $0\le t\le1/2$, the deficit $1-H_2((1+t)/2)$ lies between $t^2/2$ and $2t^2$ by integrating its second derivative $1/((1-t^2)\ln2)$ twice. For $j=a,c,d$ the singleton has $q_j\le t\le2q_j$ and the same-label pair has $t\le2q_j^2$, since $g\le q_j^6$. Each directed conditional entropy in these families lies between $q_j^2/4$ and $8q_j^2$. In family $b$ the gap $t$ decreases on passing to a pair, so each conditional entropy is nonnegative and at most $S(B)\le(4L+2)r^4$. The last bound uses $(1-t)/2\le r^4$ and $H_2(p)\le p\log_2(e/p)$. Thus $r^2\le\Delta\le172\cdot8r^2$. Also $I(A;B)\le2S(B)$ and $I(C;D)\ge1-16r^4$ since $CD$ has rank at most two. These bounds give the strict comparison for all $L\ge14$.

Measure each of $C,D$ and one corresponding spare in the computational basis. The mismatch probability in family $j$ is $q_j^2(1-q_j^2)/(1+g)\le r^4$. A bit is determined by the other bit and the mismatch indicator. Hence both conditional entropies are at most $(4L+2)r^4$. The cost in (1) is at most $4(4L+2)r^4<r^2\le\Delta$. This proves **$F+\Delta\ge0$ on the entire family**, without the approximate copy lemma. The [earlier zero-penalty argument](Exact.md) requires separable pairs in the two relevant families.

## Why repeating before measuring does not settle the theorem

Put the same [hidden coin and string][coin] on all 28 systems. Each gets the corresponding pure basis vector, conditional on a fair choice between the computational and Hadamard bases and a uniform $m$-bit string. The singleton entropy is $m$, while each pair has entropy at most $m+1$. So $\Delta\le172$ and $I(C;D)\ge m-1$.

Take $n$ independent repetitions. Even a joint measurement on all $n$ copies of $C$ yields at most $nm/2$ bits about all $n$ copies of $D$. Here is a direct check. For any positive-probability outcome, normalize its measurement effect by its trace to a state $\tau$. The posterior basis string of $n$ choices is uniform because the average input for each basis is maximally mixed. Given the basis, the posterior data distribution is the diagonal of $\tau$ in that basis.

Pair each basis string with its bitwise complement. The two diagonal entropies sum to at least $nm$. To see this, apply a uniform random binary phase mask to $\tau$ in the first basis. Averaging dephases it, so the mask's mutual information with the state is the first diagonal entropy minus $S(\tau)$. Measuring in the complementary basis turns the mask into a shift of the outcome string, giving mutual information $nm$ minus the second diagonal entropy. Data processing gives the claim. Averaging over paired bases proves the bound on information about the hidden data and hence about $D^n$, which is prepared from those data.

At $m=2^{26}$, separate local measurements lose at least **33,554,431 bits per repetition**, while $10^5\Delta$ is at most **17,200,000 bits**. Thus (1) alone cannot give the required estimate by increasing $n$. The state itself satisfies the theorem already by $I(A;B)=I(C;D)$. This isolates a limit of the measurement argument, consistent with the source's decision to glue the state to its conjugate.

## Checks and limits

[Loss.lean](Loss.lean) checks the entropy arithmetic, sharp example, purification identity under the displayed equalities, two-step estimate and final comparisons. The channel, spectral, entanglement and uncertainty arguments are written proofs. [The rational calculation](measure.py) expands all six terms, checks the bounds on 8,772 directed terms and 19,278 entangled pairs for $14\le L\le64$, and checks the hidden-basis arithmetic. We used cached Mathlib dependencies and did not rebuild Note 220. From this folder with those dependencies on LEAN_PATH, compare [the Lean transcript](Loss.log) and [finite checks](measure.log).

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Loss.lean
    python3 -I -B measure.py

[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L32-L50
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L28-L36
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L53-L68
[ssa]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Systems/Entropy.lean#L19-L33
[six]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L20-L24
[five]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/sample.tex#L9-L26
[families]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L63-L91
[coin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/gluing.tex#L7-L13
