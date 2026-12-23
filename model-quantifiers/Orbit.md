# Note 167 · An exact orbit bound for the labelled grid

**Result.** Suppose $n>0$ face flips move an object. [Lemma 6.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/orbits.tex#L16-L33) gives an orbit of at least $p^{n/2}$ for a prime modulus $p$. On the same action the orbit has at least **$p^{n+1}$** elements. For a composite modulus $q>1$ replace $p$ by its least prime factor. The exponent is attained for arbitrarily large $n$ on the note's grids. This strengthens a correct lemma. It changes a constant in the memory exponent, leaving the cube-root power of the input size unchanged.

## A more precise formula

Write $R=\mathbb Z/q\mathbb Z$, let $F$ be the set of faces, and let $C$ be the additive group of edge cycles. The [actual group](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/GridFamilies.lean#L16-L73) consists of triples $(a,b,\phi)$ with $a,b\in R^F$ and $\phi\in C$. Multiplication adds the coordinates with the extra term $\partial(ab')$ in the last one. Products of face vectors are coordinatewise. The translations $T_\phi=(0,0,\phi)$ are central.

Fix an object $x$ and its stabilizer $K$ in this group $G$. Set $C_0=\{\phi:T_\phi\in K\}$. For each face $i$ let $d_i$ be the additive order of $\partial i+C_0$ in $C/C_0$. The [obstacles](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/SmallOrbits.lean#L18-L34) are exactly the indices with $d_i>1$. Then

$$
[C:C_0]\prod_{i\in F}d_i\quad\text{divides}\quad |Gx|.
$$

This divisor is the **minimum possible orbit size for each prescribed subgroup $C_0\le C$** on the full labelled system. The proof allows the face boundaries to satisfy linear dependencies.

### Proof of divisibility

Project $K$ onto its first two coordinates, giving an additive subgroup $D\le R^F\times R^F$. Let $S$ be the first projection of $D$, and $T=\{b:(0,b)\in D\}$. Counting the two kernels gives

$$
|Gx|=[G:K]=[C:C_0]\,[R^F:S]\,[R^F:T].
$$

Order the faces. For each $i$, the possible $i$th entries of vectors in $S$ vanishing **before** $i$ form $u_iR$ for a unique positive divisor $u_i$ of $q$, with $u_i=q$ for the zero subgroup. Define $v_iR$ from $T$ in the opposite order, requiring zeros **after** $i$. Successive coordinate projections have images of size $q/u_i$ or $q/v_i$, respectively. Their kernels impose one more zero. Thus $[R^F:S]=\prod_i u_i$ and $[R^F:T]=\prod_i v_i$.

Lift the two pivot vectors to $(a,b,\phi),(0,b',\phi')\in K$. The first lift may have an arbitrary second coordinate. The [commutator formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/systems.tex#L57-L70) gives $T_{\partial(ab')}\in K$. The two relevant vectors overlap only at $i$, hence $u_i v_i\,\partial i\in C_0$ and $d_i\mid u_i v_i$. Multiplying proves the claim. If $n>0$, both $[C:C_0]$ and each of the $n$ nontrivial orders are at least the least prime factor of $q$.

### Equality and actual objects

For each $C_0$, take all triples with $\phi\in C_0$, unrestricted $b$, and $a_i\in d_iR$. This is a subgroup because every cross term $\partial(ab')$ lies in $C_0$. Its index is exactly the displayed divisor.

The action on the [unknowns of the labelled system](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/Construction.lean#L60-L77) is faithful. Fixing every local label forces $b=0$. Testing zero labels forces every $\phi_e=0$. Varying one incident face label at a time forces $a_i=0$, since its incidence coefficient is a unit $\pm1$. Let $t$ be an ordered tuple listing all unknowns, encoded by nested sets using ordinary ordered pairs. For any subgroup $K$, the set $\{g t:g\in K\}$ has stabilizer exactly $K$, since the stabilizer of $t$ is trivial. This is an existence argument about hereditarily finite objects. It makes no claim that a cheap choiceless program constructs the tuple.

For arbitrarily large sharp examples, let $\ell$ be the least prime factor of $q$. Take the $m$ parallel, consecutive edges along one straight outer edge of the box. Each is incident to two faces and those pairs are disjoint. Let $C_0$ be the kernel of the sum of these edge coordinates modulo $\ell$. The image of each incident face boundary is $\pm1$, and every other face has zero image. Hence $n=2m$, $[C:C_0]=\ell$, and the minimum orbit is $\ell^{2m+1}$.

One can also attain this minimum using the set of tuples choosing a local unknown on each selected edge, with arbitrary face labels and sum of edge values zero modulo $\ell$. Under the group action, the image has one affine constraint on the sum of the new edge values. Its $2m$ label coefficients vary independently because the incident face pairs are disjoint. The constant varies independently by a cycle translation. Distinct affine functions give distinct sets, since all labels and all sums occur in the ambient tuples.

## Effect on the program proof

The [paper's proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/tex/theorems.tex#L5-L15) takes $d$ bounding used objects by the $d$th power of active objects, and $k$ pebbles. It uses $\varepsilon=1/(4dk)$. The improved inequality $n\le\log_2 |Gx|$ permits $\varepsilon=1/(2dk)$ with the same $d,k$. Indeed, if each state has at most $2^{\varepsilon m}$ active objects, each orbit lies in a single invariant used set of size at most $2^{d\varepsilon m}$, so $n\le m/(2k)$ as required. This is an independent mathematical strengthening of the [formal argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000167-choiceless-cannot-solve-equations/lean/Choiceless/LowerBound.lean#L52-L67).

[Checker](orbits.py) · [log](orbits.log). Run `python3 orbits.py`. It enumerates every subgroup of five small test groups, checks divisibility and the minimum for each central intersection, and acts on the boundary-line examples directly. The optional `--extended` run also checked all 15,141 subgroups of the order-1,024 test group with two face images $1,2$ in $\mathbb Z/4$. Of these, 5,427 have distinct nontrivial face orders. The small test groups model the commutator law. The proof above handles the grid itself.
