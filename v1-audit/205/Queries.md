# Note 205 · Can Lean's three-query checks implement the printed line corrector?

**For the exact projective codes of [Proposition 12.1][prop], every single full-size check schedule has a permitted error pattern on which it fails more than two percentage points more often than the paper's corrector, whenever the field size is at least 101.** This survives changes to how the schedule decodes inconsistent answers. Both correctors still satisfy the promised failure bound of one third.

Here a full-size schedule means one witness to [HasChecks 3 n][checks] for a block of length $n$, used with the [uniform seed and a decoder correct on clean triples][uniform]. This proof device imposes extra conditions beyond [Definition 1.1][def]. Lean [discloses][diff] a change of code family. We kept the paper's codes fixed to isolate the change of corrector. The [tightness claim for Theorem 1.3][main] survives. The proof [uses the existence of suitably spread queries][repeat], without requiring identical behavior.

## Exact parameters and the missing bridge

Take one block, with field size $q$ and $r\ge2$.

* For $q\ge3$, evaluate homogeneous quadratics on fixed representatives of the projective points in $r+1$ coordinates. There are $n=(q^{r+1}-1)/(q-1)$ positions and dimension $\binom{r+2}{2}$. Evaluations on the coordinate vectors and pairwise sums determine all coefficients after undoing representative scalings. Put the target at infinity on each incident line. The other $b=q$ points have representatives proportional to $y+tx$, with $x$ the target and $t$ ranging over the field. After undoing the known squared scales, the three values of a quadratic determine its leading coefficient, the target value. Every three prescribed values extend to a global quadratic by extending $x,y$ to a basis. Changing exactly one answer changes the recovered value, since a nonzero linear polynomial cannot vanish at the other two points.
* For $q=2$, use the [binary trace construction][prop] of length $4^r$. Each pair coefficient is determined by evaluations at points with only those two coordinates nonzero. Indeed the two traces of $c$ and $\omega c$ distinguish the four possible coefficients, where $\omega^2+\omega+1=0$ in the four-element field. This gives dimension $2\binom r2=r(r-1)$. Each affine line has $b=3$ other points. The quadratic sums to zero over the line, and trace preserves this identity.

The [formal construction][quad] instead has dimension $s^2$ and length $q^{2s}$ in odd characteristic or $q^{4s}$ in characteristic two. For example at binary length 256 the two constructions give dimensions 12 and 4. An exact projective length is $1$ modulo $q$ and cannot equal either positive power of $q$.

Fix a target. The punctured lines partition the $n-1$ remaining positions into sets of size $b$. The paper chooses a random line and three distinct other positions uniformly. Its failure probability on one corrupted nontarget is exactly $3/(n-1)$. In a full-size schedule every query slot is injective on at least $n$ seeds, hence bijective. The target occurs in each slot once, and a single error anywhere causes failure with probability at most $3/n$. This rules out even a mixture of full-size schedules reproducing the printed behavior on every input.

Nevertheless the exact codes admit full-size schedules. Cycle each punctured line in any order, fixing the target to obtain a permutation $\sigma$. On uniform seed $j$ read $j,\sigma j,\sigma^2j$. The target seed just reads the target three times. Every other seed gives a determining triple. For the paper's direct sum of $t$ blocks the total allowance at radius $1/(10t)$ is $n/10$ errors. Even if all are in this block, the schedule fails with probability at most $3/10$. For the printed corrector the bound is $3n/(10(n-1))\le13/40$ since $n\ge13$. This verifies the precise parameter claim separately from Lean's alternative family.

## A gap on noisy words for every full-size schedule

Now take $q\ge101$, $n\ge10303$ and the projective code. Every determining triple avoiding the target must consist of three distinct other points on a line through the target. Indeed, if a pair spans a subspace missing the target, one linear form vanishes there but not at the target. A second form does the same for the remaining point. Their product contradicts determination. A repetition also allows such a pair. If no such pair exists the three distinct points must be on the same target line.

There are at most three seeds that read the target. Discard the target and every other point in those seeds, at most seven positions altogether. Join remaining positions if a seed reads both. Each has degree at most six, since it occurs once per slot. Greedily choosing a position and removing it and its neighbors yields at least $(n-7)/7$ independent positions. Corrupt $m=\lfloor n/10\rfloor$ of them in the zero codeword, changing each to one.

Each error occurs on three distinct seeds, and no seed sees two errors. Since every answer triple on a punctured line extends to a codeword, the decoder must return the interpolated symbol on these seeds. The schedule therefore fails with probability **exactly $3m/n$**.

For comparison let $e$ count errors on a punctured line, and put $z=e/(q-2)$. When $z\le1$, the probability of avoiding all errors in three draws without replacement is at least $(1-z)^3$. Thus the printed conditional failure probability is at most

$$
\frac{271}{1000}+\frac{243}{100}\left(z-\frac1{10}\right).
$$

This is the tangent bound for $1-(1-z)^3$ at $1/10$ and exceeds one for $z>1$. The mean of $z$ is $mq/((n-1)(q-2))\le103/1000$. Consequently the printed failure is at most $0.27829$, while $3m/n>0.299$. This proves the stated separation. The error pattern can depend on the schedule.

**Concrete example.** Over the field of order 101, take the projective plane and target $(0,0,1)$. On each incident line take the representatives $(1,v,t)$ or $(0,1,t)$, cycling in increasing order of $t$. On ten lines change the zero word to one at $t=0,3,\ldots,30$, and on the other 92 lines at $t=0,3,\ldots,27$. There are 1,030 errors. Direct interpolation gives failure $4681/17170$ on the printed distribution and $3090/10303$ on the cyclic schedule, a difference of about 2.73 percentage points.

## Query distributions and verification

Even ignoring order, the printed distribution has $M=(n-1)\binom b3/b$ equally likely triples. A schedule has at most $n-1$ seeds on this support because some seed reads the target. Its overlap with the printed distribution is at most $\min((n-1)/n,(n-1)/M)$. The cyclic schedule attains it. For $b=3$ each unordered triple occurs three times, and for $b\ge4$ all the nontarget triples in that schedule are distinct. Hence the minimum total variation distance is $1/n$ for $b=3,4$ and $1-6/((b-1)(b-2))$ for $b\ge5$. This sharp formula concerns one schedule. It does not apply to mixtures.

[Schedule.lean](Schedule.lean) uses the [extracted predicate](extract.py) and proves the slot, schedule, interpolation, parity, overlap and numerical inequalities. The [13 reports](Schedule.log) use only standard Lean axioms. The projective geometry, independence argument, dimensional counts and application to the source above are written proofs. [triples.py](triples.py) checks the generator ranks, line identities, marginals and overlap on ten finite instances comprising [342,128 target and triple pairs](triples.log), then separately computes the two failure probabilities in the larger example. No full upstream build was performed.

Run with SRC pointing to the pinned checkout, Lean 4.34.1, the pinned Mathlib available on LEAN_PATH and Python 3.10 or later.

~~~sh
python3 -I -B extract.py "$SRC" | lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true --stdin | diff -u Schedule.log -
python3 -I -B triples.py | diff -u triples.log -
~~~

[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/examples.tex#L7-L21
[checks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Constructions/Checks.lean#L22-L26
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Constructions/Checks.lean#L33-L65
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/intro.tex#L13-L15
[diff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/README.md#L42-L50
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/tex/intro.tex#L28-L32
[repeat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Constructions/Tight.lean#L29-L52
[quad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Constructions/Quadratic.lean#L54-L89
