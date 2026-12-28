# Note 196 · Can the walk miss half the odd permutations?

**One law can, even if it passes every tuple test and has arbitrarily small signed error. The long product in Theorem 1.4 cannot, once $C/n<1$ and the odd permutations have positive total probability.** In fact every permutation of either occupied parity has nearly the same probability as the others of that parity. This holds at the length already budgeted in the [published proof][blocks], even if the rarer parity has vanishingly little mass.

The [paper][paper] and [formal statement][whole] both bound an additive error after multiplying probabilities by $n!$. A gap would arise if the proof used that estimate alone to infer a relative error within the rare class. The [support argument][support] needs only the favored class, and the [word proof][words] pays for one additional generator. There is no such error in [Theorem 1.1][diam]. The stronger conclusion below follows by retaining the independent factors. It uses the mixing lemmas as stated, without inferring product behavior from the incomplete observations in [63](../../statement-comparisons/Levels.md) or [64](../../model-examples/Walk.md). See the [previous product test](Walks.md) for those observations.

## A missing implication, and an exact bound after two blocks

Let $N=n!/2$ for $n\ge4$. Write $p_s$ for the probability that a sample from $\mu$ has parity $s$. The [signed estimate][sign] with error $\varepsilon=2d$ is exactly

$$
|N\mu(h)-p_s|\le d,\qquad s=\operatorname{sgn}h.
$$

Indeed $1+(\mathbb E_\mu\operatorname{sgn})s=2p_s$. Take $0<d\le1/2$, set $p_+=1-d$ and $p_-=d$, and choose $f$ taking values $+1,-1$ equally often on each class. This is possible since $N$ is even. Put $N\mu(h)=p_s+d f(h)$. This law misses half the odd permutations. Any full ordered tuple determines the acting permutation given its image, so its [collision score][tuple] at length $n$ is

$$
a_n=n!\sum_h\mu(h)^2=2((1-d)^2+d^2+2d^2)=2-4d+8d^2\le2.
$$

Thus it mixes every tuple length by [monotonicity][mono]. Even $t=n$ passes the threshold for sufficiently large $n$, since $n\ge10^6\log n$ eventually. This example concerns one law, without the required long factorization.

Now take two [independent][prod] blocks with laws $\mu,\nu$ satisfying the same signed estimate. For a target $g$ let $p$ be the even mass of $\mu$ and $q$ the mass of the parity of $g$ under $\nu$. The product has mass $c=pq+(1-p)(1-q)$ on that class. If $c>0$ then

$$
\left|\frac{N(\mu*\nu)(g)}c-1\right|\le\frac{d}{1-d}=\frac{\varepsilon}{2-\varepsilon}.
$$

To prove this, average $x_h=N\mu(h)$ and $y_h=N\nu(h^{-1}g)$ over each parity of $h$ separately. Their means are $(p,q)$ on the evens and $(1-p,1-q)$ on the odds, since $h\mapsto h^{-1}g$ bijects the corresponding classes. The sum of the two averages of $xy$ is $N(\mu*\nu)(g)$. For means $a,b$, the absolute difference between the average of $xy$ and $ab$ is at most $d\min(d,a,b)$. Center both variables to get $d^2$, or center just one and use nonnegativity of the other to get $da$ or $db$.

Set $u=\min(p,q)$, $v=\min(1-p,1-q)$ and $s=u+v\le1$. Then $c=s-2uv\ge s-s^2/2\ge(1-d)\min(s,2d)$. The last inequality follows directly for $s\le2d$ and by monotonicity on $[2d,1]$ otherwise. Adding the two error bounds gives at most $d\min(s,2d)$, as required.

**Equality in both directions.** Fix an odd $g$. Pair the example above with $N\nu(h^{-1}g)=1-p_s+\tau d f(h)$ for $\tau=\pm1$. This permutes the same weights within each parity of the second law. Both pass all tuple tests. Now $c=2d(1-d)$ and $N(\mu*\nu)(g)-c=\tau 2d^2$. At $\varepsilon=1$ the lower endpoint even permits a missing target. Sharpness concerns two signed estimates plus the tuple tests. We do not claim the extremizers occur as long blocks.

## Check against the actual length hypothesis

Choose the witnesses displayed in [the proof from one third to the full group][third]. They give $r=4\cdot2^{40}$ and $C=\max(50r,(M!+2)M)$ for an unspecified cutoff $M$. The [outer proof][blocks] takes $\max(2r,C)=C$. This is one admissible choice of the existential constants. Let $B=(\log n/\log t)^{30\log n}\ge1$. Then

$$
25r\lceil B\rceil\le50rB\le CB.
$$

Split the ordered list into 25 consecutive blocks of at least $r\lceil B\rceil$ factors each, giving the last any excess. Subdivide each into $r$ pieces of length at least $\lceil B\rceil$. By the [two intermediate results][whole] every piece mixes $\lfloor n/3\rfloor$ points and every block has signed error at most $\varepsilon=C/n$. The same argument applies to any contiguous union of blocks. Splitting once into two such unions therefore proves the relative bound above. For $\varepsilon<1$ every member of every occupied class is reached. Both classes occur precisely when some factor gives positive probability to both signs, by independence and multiplicativity of sign.

This concerns the exact list of factors. It leaves intact the [earlier example](../../audit-dec27/sign196/README.md) where only one parity occurs. A walk may also rest or ignore generators, so this does not make the [word bound][diam] an exact length guarantee.

### A quantitative check for very small class mass

For $k\ge2$ blocks and $0<\varepsilon<1$ the relative error is also at most $k\varepsilon^{k-1}$, hence at most $25(C/n)^{24}$ here. To see why the small denominator is harmless, replace each block law by its residual $R_i$ after subtracting its average on each parity. Averaging on parity classes is convolution on either side with the uniform law on the even subgroup. This central averaging operator is idempotent, so the product residual is exactly $R_1*\cdots*R_k$. Each residual has maximum absolute entry at most $\varepsilon/n!$ and sum of absolute entries at most $\varepsilon$.

For target class mass $c\ge1/2$, bound one residual by its maximum and the others by their absolute sums. Dividing the resulting pointwise bound $\varepsilon^k/n!$ by $c/N$ gives at most $\varepsilon^k$. For $0<c<1/2$, no block is balanced and its minority mass $m_i$ satisfies

$$
1-2c=\prod_i(1-2m_i)\le1-2m_i.
$$

The majority signs multiply to the majority output sign. Every term contributing to the rare target therefore uses some minority sign. Sum absolute values over these $k$ possibilities, allowing overcounting. On the minority sign the absolute sum of $R_i$ is at most $2m_i\le2c$. Use a **different** block for the maximum bound, since fixing all the other factors uniquely fixes that one even in a noncommutative group. This gives $2kc\varepsilon^{k-1}/n!$. Dividing by $c/N$ proves the claim.

## Reproduction and limits

[Parity.lean](Parity.lean) proves the finite-array bounds, the scalar sharpness identities, positivity and the length inequality. The [seven axiom reports](Parity.log) show only standard axioms. The translation to permutations, the use of the upstream lemmas, the witness choice and the many-block argument above are written deductions. This check does not rebuild the upstream project.

[classes.py](classes.py) checks every ordered pair of laws of denominator 7 or 8 separately on $S_3$ with signed error at most one, all six targets, 360 deterministic longer words and the two endpoints on $S_4,S_5,S_6$ with four values of $d$. The [integer checks](classes.log) exercise the inequalities independently of the large-degree threshold. They do not simulate the theorem's full length.

Run here with the pinned Mathlib build on LEAN_PATH and Python 3.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Parity.lean | diff -u Parity.log -
python3 -I -B classes.py | diff -u classes.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L54-L63
[prod]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L26-L34
[tuple]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L45-L61
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L68-L73
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Tuples.lean#L57-L58
[diam]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L18-L23
[whole]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L79-L95
[third]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/WholeGroup.lean#L96-L114
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/WholeGroup.lean#L116-L133
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Sign.lean#L40-L59
[words]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L49-L60
