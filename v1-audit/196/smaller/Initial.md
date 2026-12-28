# Note 196 · A walk can fail long after every permutation is reachable

**The choice of step distribution matters even for the generating sets in Theorem 1.1.** In both groups there are sets of $K$ generators including the identity for which every element has a directed word of length below $n^2$, yet uniform steps require order $Kn^2$ to mix one point. Here $K$ can exceed the entire proposed word budget by an arbitrarily large factor.

[The paper][paper] first discards generators. [Lean][walk] explicitly distinguishes a guarantee for uniform steps, whose length depends on the size of the set, from the existence of **some** walk of bounded length using only the supplied generators and rests. The latter suffices. We give an independent bound for directed walks that also reduces the initial exponent from $4t+4$ to $2t+2$.

## Slow uniform steps on both groups

Take $n\ge10$, $q=\lfloor n/2\rfloor$, $r=n-q$, $s_i=(i,i+1)$ and $a=s_1$. Use these two sets on $1,\ldots,n$, with the smaller groups acting on the first $q$ points.

| Group | Step set | Size $K$ |
| --- | --- | ---: |
| $S_n$ | $S_q\cup\{s_i:q\le i<n\}$ | $q!+r$ |
| $A_n$ | $A_q\cup\{a s_i:q\le i<n\}$ | $q!/2+r$ |

Both sets are closed under inverses. Sorting by adjacent swaps gives a word of length at most $n(n-1)/2$. For an even target the length is even. Replace each consecutive pair $s_i s_j$ by $(s_i a)(a s_j)$. Each factor lies in the second set, since $a$ commutes with the tail swaps. This proves generation and the word bound.

Let $P$ be the one-point transition matrix. For a unit vector $f$ vanishing on the first $q$ points write $f_j=f(q+j)$ and $f_0=0$. Then

$$
\langle f,(I-P)f\rangle=K^{-1}\sum_{j=1}^r(f_j-f_{j-1})^2.
$$

Use the two normalized vectors $f_j\propto\sin(\ell\pi j/(r+1))$ for $\ell=2,4$. Both sum to zero by reflection. Adding the last edge to $f_{r+1}=0$ gives the path with zero endpoints. Substitution into $2f_j-f_{j-1}-f_{j+1}$ gives distinct eigenvalues $2-2\cos(\ell\pi/(r+1))$, hence orthogonal vectors. Their two energies for $I-P$ are at most $\ell^2\pi^2/(K(r+1)^2)$.

Here $P$ is symmetric. For each eigenvalue $x$, convexity gives $x^{2m}\ge1-2m(1-x)$ for $m\ge1$. Sum the diagonal entries of $P^{2m}$ on the two vectors and the normalized constant vector. The remaining diagonal entries are nonnegative, so the [collision score][score] satisfies

$$
a_1(\mu^{*m})=\operatorname{tr}(P^{2m})
\ge3-\frac{40\pi^2m}{K(r+1)^2}>2
\qquad\text{if }m\le K(r+1)^2/400.
$$

Consequently [every longer tuple test][more] also fails. At $n=20$, the first successful one-point tests take **12,824,642** and **6,412,339** steps respectively. Every target has a word of length at most 190.

## Check at the actual threshold

Set $L=\log n$, $H=\log L$ and $t=\lceil10^6 L^2/H\rceil$ [as in Lean][choice]. At $n=2^{36}$ we have $24<L<26$, $3<H<4$, and $L<t<226{,}000{,}000<n/3$. Thus $t\log t\ge10^6 L^2$ and both groups act transitively on the tuples. In the alternating case one can repair the parity of a map by swapping two unused images.

The last $2^{34}$ factors of $q!$ give $\log K\ge(34\cdot2^{34}-1)\log 2>389\cdot10^9$. Both $(4t+4+31H)L$ and $10^7 L^3/H$ are below $60\cdot10^9$. Even allowing either of those exponents, the full uniform walk still fails the first test. This compares numerical budgets and assumes no explicit cutoff for Lean’s eventual estimates. The same separation holds for every sufficiently large $n$ and every fixed coefficient in the [word bound][main], since $\log K$ grows at least as fast as a positive constant times $n\log n$.

Discarding moves fixes the problem. In the first family keep just the adjacent swaps and the identity. In the second keep $a s_i$ for $1\le i<n$, including the identity. The inverse $s_i a$ needed above is present except when $i=2$, when it equals $(a s_2)^2$. These are genuine directed products. Removing any nonidentity move from either reduced set leaves the corresponding initial segment invariant.

## Independent upper bound for arbitrary directed steps

Let $P$ now be the uniform average of $K$ permutations of a set of size $N$ that generate a transitive action and include the identity. Repetitions of the induced permutations are allowed. We prove that **$\lceil KN^2/2\rceil$ steps suffice** to bring the sum of squared transition probabilities down to two. This matches the order of the examples for $N=n$. The one-point set is automatic. Otherwise $K\ge2$.

Write $Q=P^T P$ and $B=I-Q$. Every proper nonempty cut $U$ has weight

$$
\sum_{i\in U,j\notin U}Q_{ij}
=\sum_x P(x,U)P(x,U^c)\ge c=2(K-1)/K^2.
$$

Some step crosses the cut, hence that permutation crosses in both directions. At each of two distinct starting points both sides have probability at least $1/K$, using the rest step. Each product is therefore at least $(K-1)/K^2$.

Sort a real vector $f$ by value and write $d_i$ for its consecutive gaps. For each pair of entries the squared difference dominates the sum of the squared gaps between them. Hence

$$
f^T B f=\sum_{i<j}Q_{ij}(f_i-f_j)^2\ge c\sum_i d_i^2
\ge \frac{c}{N-1}(\max f-\min f)^2.
$$

Restrict all operators to the mean-zero space, which both $P$ and $P^T$ preserve. There $B$ is positive definite. Applying the last inequality to $f=B^{-1}(e_i-e_j)$ gives $(e_i-e_j)^T B^{-1}(e_i-e_j)\le(N-1)/c$. The sum of the outer products of these differences over $i<j$ is $N$ times the identity on this space. Thus

$$
D=\operatorname{tr}(B^{-1})\le(N-1)^2/(2c)\le KN^2/2.
$$

Let $x_m$ be the squared Frobenius norm of $P^m$ on this space. The full score is $1+x_m$. For an orthonormal eigenbasis of $B$ with eigenvalues $b_i$, write $w_i$ for the diagonal entries of $P^m(P^m)^T$ in that basis. They lie in $[0,1]$ because an average of permutations is a contraction. Then

$$
x_m=\sum_i w_i,\qquad
x_m-x_{m+1}=\sum_i b_iw_i,\qquad
x_m^2\le D\sum_i b_iw_i^2\le D(x_m-x_{m+1}).
$$

Unless the excess is already zero, its reciprocal increases by at least $1/D$ per step until it vanishes. Thus $x_m\le D/m$ for $m\ge1$. This argument uses no eigenbasis of the directed step matrix. The transpose occurs only in the norm calculation.

## Consequence for the proof

[Selecting at most $n^2$ steps][select] and taking $N=n(n-1)\cdots(n-t+1)\le n^t$ gives mixing by $n^{2t+2}$ steps, with support inside the original generators and the identity. This replaces [Lemma 8.1 and the initial walk estimate][start] for the diameter argument. The [remaining factor][finish] is still $n^{31H}$ for sufficiently large $n$. In fact for any fixed $\delta>0$, taking $t=\lceil(500000+\delta)L^2/H\rceil$ gives $t\log t/L^2\to10^6+2\delta$ and $(2t+2+31H)L/(L^3/H)\to10^6+2\delta$. Every coefficient strictly above $10^6$ therefore suffices eventually using the original threshold. For $3\le n$ below the eventual cutoff, shortest directed paths have fewer than $n!$ edges because repeated vertices can be deleted. Positive $L^3/H$ allows a single larger constant over that finite range, as in the [formal proof][finite].

These are written deductions. [initial.py](initial.py) checks directed reachability and deletion of each nonidentity move on six and seven letters. It checks the first two-point crossing after reduction, including the nonsymmetric alternating walk, and the first one-point crossing before reduction at four larger degrees. It uses outward-rounded integer matrix products with denominator $2^{128}$. Every comparison separates strictly or certifies the weak upper bound. Monotonicity follows from contraction. The final checks use rational bounds on the logarithms at $2^{36}$, including $\log 2>2/3$ from integrating the tangent to $1/x$ at $3/2$ on $[1,2]$. Run `python3 -I -B initial.py` and compare [initial.log](initial.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/diameter.tex#L20-L32
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L10-L17
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L48-L59
[score]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L48-L61
[more]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L57-L67
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L99-L110
[select]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/FewPoints.lean#L139-L153
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/diameter.tex#L5-L18
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L48-L74
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L76-L96
