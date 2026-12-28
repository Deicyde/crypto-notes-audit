# Note 219 · Can the fingerprint budget be reduced?

**The coefficient one in [Lemma 7.2, Step 2][paper] is asymptotically sharp for the published container rule.** There are [layer systems][layers] at the exact length cutoff of Proposition 2.5 where the first two windows cannot split. A single face in both windows needs at least $(1-o(1))k$ fingerprint elements, where $k=bn/\delta$. It has exponentially many shortest encodings. Every container that passes the size test needs a fingerprint larger than $k(1-3/p)/4$, with $p$ tending to infinity.

The counting step survives. [Lean picks one encoding per face][count]. The [paper][paper] may include every encoding in its upper bound. We find no failure of the [recursion][minor] or the [diameter bound][result]. The example tests the combinatorial argument. We do not claim that the layers arise from a polyhedron or that they maximize length.

## A family at the parameters of the first round

Take $r\ge12$ and $d=2^{6r^2-3r}$. The [choice in Corollary 9.1][choice] gives exactly $r$, since $6(r-1)^2<\log_2(2d)\le6r^2$. Write the [round parameters][params] and [container scales][scales] as

$$
p=32r4^r,\quad \rho=1/(2p),\quad \delta=1/(16p),\quad
\ell=\ln(8p),\quad q^r=4p\ell d,\quad
h=q^{r-1}/n,\quad b=\rho^2h/(32\ell).
$$

Here $n$ will be the number of labels, and $k=bn/\delta=q^{r-1}/(8p\ell)=d/(2q)$. Choose an integer $t$ with $1+2/p\le k/t\le1+3/p$, and put $s=\lfloor(d-1)/t\rfloor$. Indeed $q\ge2^{6r-3}\ge p^2$ and $\ell\le\sqrt p$, so $k\ge2p$ and the interval for $t$ has length greater than one. Also $s\ge p^2$ since $d/t=2qk/t>2p^2$.

Use $H=M(r,d)$ layers. Each of $t$ independent blocks has $p$ groups of $s$ slots each, with $H$ labels per slot. In each block a face may select labels from just one group and at most one label per slot. Layer $i$ also allows its own optional marker $i$. Thus $n=H(pts+1)$. Rank is $ts+1\le d$. Faces without markers persist everywhere. Each maximal face contains the unique marker of its layer. This verifies convexity and the maximal-face rule together.

[Initially][start] every element is at level $r$ and [no weight has been removed][use]. The rank bound supplies the required initial smallness at $h_r$. The first split test uses $h=h_{r-1}$ on the whole ground set. At weight $x$ the partition function in any window of $w$ layers is

$$
(1+wx)\left[1+p\big((1+Hx)^s-1\big)\right]^t .
$$

The bracket counts the empty block just once. Both windows contain the entire family without markers.

## Why splitting fails

Put $C=psHb/\delta=(k/t)/(1+1/(pts))$, so $1+3/(2p)<C<2$. Write $a=Hh=8\ell C/s$. The logarithm of the common data count per block is at least

$$
\ln(p/2)+s\ln(1+a)
\ \ge\ \ln(p/2)+8\ell C-32\ell^2C^2/s
\ >\ 8\ell k/t.
$$

Here $(1+a)^s\ge1+sa>2$ lets us bound the bracket below by $(p/2)(1+a)^s$. Then use $\ln(1+a)\ge a-a^2/2$. For the last inequality, $32\ell^2 C^2/s+8\ell C/(pts)\le128/p+16/p^{5/2}<1<\ln(p/2)$. Summing gives more than $2\rho hn$. For any split of the labels, each common face maps injectively to its two restrictions, one in each window, with the product of their weights unchanged. Consequently the two log counts cannot both be at most $\rho hn$. This forces the sharing branch of the [actual dichotomy][dichotomy].

## Why the fingerprints are long

Fix a common face $I$ that fills all slots of one group in each block. A [fingerprint][finger] is a subset $T$ of $I$ with $I\setminus T\subseteq\Gamma(T)$. For each unused label, the [container][container] tests whether adding it leaves a fraction **strictly greater** than $1-\delta$ of the current link count at weight $b$.

Write $B=Hb=C\delta/(ps)<\delta$. In any block untouched by $T$, the ratio for a single label is

$$
R=\frac{(1+B)^{s-1}}{1+p((1+B)^s-1)}.
$$

Inverting and using $(1+B)^s\ge1+sB$ gives $1/R=(1+B)[1+(p-1)(1-(1+B)^{-s})]\ge1+(p-1)sB/(1+sB)>1/(1-\delta)$. The strict inequality follows from $C(1-\delta-1/p)>1$. No label of this block enters the container. Once one label is selected, every remaining slot in its group has ratio $1/(1+B)>1-\delta$ per label. Thus the minimum is exactly $t$, with $s^t$ different minimum fingerprints of the same $I$, and $t/k>1-3/p$.

More generally a face meeting $j$ blocks exposes at most $Hj(s-1)+H$ labels, including all possible markers. Exceeding the [density threshold][scales] of $n/(4p)$ requires $j>t/4$. At $j=t$, one selected label per block leaves $Ht(s-1)>n/(4p)$ eligible data labels. Their independent slots already give the required log density by $\ln(1+B)\ge(1-\delta)B$. Eligible markers, if included, obey the same inequality with $wb\le B$.

For any fixed fingerprint, the remainder uniquely recovers the face by union with that fingerprint. Nonnegative product weights therefore give the upper bound by summing over all possible remainders inside each container. Multiple encodings cannot cause an undercount. The [formal proof][count] groups by one chosen fingerprint. Its intermediate equality needs no uniqueness assumption. It even allows extra fingerprints outside the set being counted, which only adds nonnegative summands.

## Reproduction

Run `python3 -I -B fingerprints.py`. The [script](fingerprints.py) computes every link directly on a reduced 18-label instance, including the exact equality case of the strict test. It checks the weighted count with unequal rational weights on two ground subsets. Separately, rational bounds on logarithms and integer root bracketing verify the displayed inequalities for the actual $r=16,32,64$ families without enumerating their layers. The [log](fingerprints.log) gives the sizes and bounds. The general result is a written proof.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/dichotomy.tex#L39-L52
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/layers.tex#L9-L17
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Containers.lean#L91-L110
[minor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/layers.tex#L70-L89
[result]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L42-L51
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/diameter.tex#L5-L13
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L3-L11
[scales]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/dichotomy.tex#L4-L21
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L114-L121
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L55-L68
[dichotomy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Dichotomy.lean#L82-L92
[finger]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Containers.lean#L70-L89
[container]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Containers.lean#L45-L49
