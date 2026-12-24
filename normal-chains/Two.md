# Note 195 · Two free generators suffice

**The free group in Theorem 1.2 can always be chosen to have rank two.** This is the smallest possible rank. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L7-L26) and the [Lean conclusion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L94-L142) ask for some finite rank. Their construction starts at rank $(q-1)^2$, which is 3,969 in the example over 64 elements. We change only the group words in the entries. We keep the matrix size, field, prime-power indices condition and the **entire sequence of normalized nullities** along each chain. The index values themselves can grow.

The main issue is normality. Simply putting a free subgroup inside a larger free group does not give compatible finite quotients. Passing to the intersection of the conjugates of a subgroup can change a normalized nullity. The following transfer avoids that step.

## 1. The embedding and the assertion

Write $F=\langle x,t\rangle$ for the free group of rank two, put $x_j=t^jxt^{-j}$, and use $[u,v]=uvu^{-1}v^{-1}$. For the free group $H$ with basis $h_1,\ldots,h_r$, $r\ge1$, use the fixed embedding
$$
\boxed{\quad h_i\longmapsto [[x_i,x_{r+1}],[x_0,x_{r+1}]] .\quad}
$$
It works simultaneously for all primes. If $Y_m$ is **any** descending chain of normal subgroups of $p$-power index in $H$ with trivial intersection, there exists such a chain $P_m$ in $F$ satisfying
$$
H\cap P_m=Y_m\quad\text{for every }m .
\tag{1}
$$
Here and below we allow repeated terms, as in the [definition of a residual chain](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L34-L45).

We use ordinary groups throughout. A group is residually $p$ if every nonidentity element survives in some finite $p$-group quotient. We spell out the separation arguments because residual $p$ alone does not give (1).

## 2. Two facts about finite approximations

We use the [normal form theorems for amalgams and HNN extensions](https://people.maths.ox.ac.uk/bays/GGI22/script.pdf#page=40) and the [Bass–Serre tree of a graph of groups](https://pi.math.cornell.edu/~jfmanning/teaching/notes/graph_of_groups.pdf#page=9). Only finite paths of amalgams and a single vertex with loop edges will occur.

* A finitely generated free group is residually $p$. For a direct proof, send its generators to $1+X_i$ in the noncommutative polynomial algebra over $\mathbb F_p$ truncated above some total degree. The elements with constant term one form a finite $p$-group. In a reduced nonempty product of syllables $g_i^n$, the lowest nonconstant term of $(1+X_i)^n$ has exponent $p^{v_p(n)}$ with nonzero coefficient, also for negative $n$ by inversion. The product of those terms has as many variable runs as there are syllables. It cannot arise by skipping any syllable and its coefficient is nonzero. Truncate at its total degree.
* Suppose the fundamental group of a finite graph of finite $p$-groups has a homomorphism to a finite $p$-group injective on each vertex group. Its kernel intersects every conjugate of every vertex group trivially. It therefore acts freely on the Bass–Serre tree and is free, of finite rank by finite index and finite generation. For any prescribed nonidentity element of the kernel, intersect all kernels of maps from the kernel to finite $p$-groups up to an order sufficient to detect that element. There are only finitely many such kernels. The intersection is characteristic of $p$-power index, hence normal in the whole group and still of $p$-power index there. This proves residual $p$. Taking products of maps retains any prescribed finite list of distinctions, including the original vertex injections.

For a finitely generated free group on a finite set $I$, write $C_n(I)$ for its quotient by the intersection of kernels of all maps to $p$-groups of order at most $p^n$. These are finite $p$-groups. Assigning arbitrary words to the free generators induces maps at the same depth $n$, by precomposition. In particular deletion of generators gives retractions, and inclusion of a subset gives an injection since deletion is a left inverse.

## 3. Extending an arbitrary chain through one commutator

First embed $H$ in the free group on $a,b_1,\ldots,b_r$ by $h_i=[b_i,a]$. To see injectivity, start with the base group $H*\langle a\rangle$ and adjoin stable letters $b_i$ with relations
$$
b_i a b_i^{-1}=h_i a .
$$
This is a multiple HNN extension identifying infinite cyclic groups, so its base embeds. Eliminating all $h_i$ gives precisely the stated free group.

At stage $m$ replace $H$ by $A=H/Y_m$ in this presentation, with $\bar h_i$ the images of its generators. We claim the resulting group $J_m$ is residually $p$, and the maps to the $J_m$ eventually detect each nontrivial word of the original free group.

For eventual detection take a reduced HNN expression. In the base, a finite list of nontrivial words of $H*\langle a\rangle$ stays nontrivial in $A*\langle a\rangle$ eventually by free product normal form and the descending residual chain. This also preserves all required failures of membership in the associated cyclic subgroups. For $g=1$ or $h_i$, an element $u$ of the base belongs to $\langle ga\rangle$ precisely when
$$
u=(ga)^{e(u)},\qquad e(u)=\text{exponent sum of }a.
$$
Thus each forbidden cancellation is excluded by preserving a single nontrivial base word. Britton's lemma proves eventual detection, with the case of a pure base word handled directly.

For residual $p$ of $J_m$, fix a nontrivial reduced expression there. Its base $B=A*\langle a\rangle$ is residually $p$. Indeed, for a finite list of base words replace the infinite cyclic factor by a sufficiently large cyclic $p$-group so that the nonzero syllables survive. The free product of the two finite factors maps to their direct product injectively on both factors, so Section 2 applies.

Choose a finite $p$-quotient of $B$ distinguishing the required nonidentity base words and the failures of cyclic membership just described. Make its kernel smaller by intersecting the preimages of that kernel under the following finite collection of endomorphisms, $g\in A$:
$$
T_g|_A=\mathrm{id},\quad T_g(a)=ga,\qquad
R_g|_A=1,\quad R_g(a)=ga .
$$
This collection contains the identity and is closed under composition. The refined quotient $B_0$ is still a finite $p$-group, and all these maps descend. Each $R_g$ retracts onto the cyclic subgroup generated by the image of $ga$. Thus the inequalities $u\ne R_g(u)$ still certify nonmembership **after** reduction. Each $T_g$ is an automorphism, and the group of these automorphisms is a quotient of the opposite group of $A$, hence a $p$-group.

Form the HNN extension with vertex $B_0$ and the same relations. The two cyclic groups for each letter are isomorphic by $T_{\bar h_i}$. The selected word is still nontrivial by normal form. This extension maps to the finite semidirect product of $B_0$ by the displayed automorphism group, sending $b_i$ to $T_{\bar h_i}$ and embedding $B_0$. Section 2 now separates the word in a finite $p$-group. This proves the claim.

Enumerate the ambient free group. For each $m$ choose one finite $p$-group image of $J_m$ that embeds the finite subgroup $A$ and retains the nonidentity images among the first $m$ words. Intersect the kernels on the ambient free group through stage $m$. They give a residual chain there, and on $H$ the intersection is precisely $Y_m$ because the prescribed chain descends.

Apply this extension twice, the second time sending $a$ to $[c_0,y]$ and each $b_i$ to $[c_i,y]$. We obtain a residual chain on the free group $K$ with ordered basis
$$
c_0,c_1,\ldots,c_r,y
$$
that restricts to the given chain on $H$. Importantly, deleting either endpoint of this list kills all of $H$.

## 4. Joining overlapping copies without identifying extra words

Let $k=r+2$. In the free group on the symbols $x_j$, $j\in\mathbb Z$, identify every consecutive block of $k$ letters with the ordered basis of $K$. We first construct finite approximations on finite intervals of these letters.

At each stage take the finite quotient of $K$ just obtained and refine it by taking its joint image with the maps obtained by deleting to **every proper subinterval** $I$ and passing to $C_{n_m}(I)$. Choose $n_m$ increasing, at least $m$, and large enough that the original stage quotient has order at most $p^{n_m}$. These extra maps kill $H$. In the resulting quotient $V_m$ every proper subinterval generates exactly $C_{n_m}(I)$, with deletion onto it a retraction. Indeed, the original-stage restriction factors through that group by size, as do all the other projections by functoriality. The projection for $I$ itself gives the reverse inclusion of kernels. The $V_m$ remain nested quotients and eventually distinguish any nontrivial word in one block.

For a finite interval of length at least $k$, take a copy of $V_m$ on each consecutive block of length $k$ and join consecutive copies by amalgamation over the common $k-1$ letters. The overlaps are the identical marked groups $C_{n_m}$ just proved. Denote the resulting path of groups' fundamental group by $J$. It maps to the direct product of its vertex groups, injectively on each vertex. To project onto a chosen vertex, retain its letters and set the others to one. On every other vertex this is deletion to a proper subinterval followed by inclusion, or the trivial map. These maps agree on overlaps. Thus Section 2 applies to $J$.

For each **fixed** finite interval, every nontrivial word of the free group on its letters survives in $J$ for all sufficiently large $m$. For length $k$ this was proved above. Induct on length, writing the free group as the amalgam of the shorter prefix and the last full block over their common letters. For each syllable $u$ required to remain outside the overlap, the word $u\,\rho(u)^{-1}$ is nontrivial, where $\rho$ deletes all letters outside the overlap. It survives in the corresponding factor eventually by induction. Deletion to the overlap descends on both factors, by the same projection argument as above, so the syllable still lies outside it. Amalgam normal form now proves the claim. A word wholly in one factor is covered directly by induction. Enlarging an interval retains its path subgroup injectively, again by normal form.

## 5. Closing up to two generators

The subgroup of $F$ of words with $t$-exponent zero is freely generated by $x_j=t^jxt^{-j}$, $j\in\mathbb Z$. Indeed, moving powers of $t$ to the right rewrites any such word, and expanding a reduced product of powers of the $x_j$ separated by changes of index leaves nonzero intervening powers of $t$.

At stage $m$ use the interval $[-m,m+k]$. Take a finite $p$-image $P$ of its path group $J$ retaining all its vertex groups and all nontrivial images among the first $m$ words on the infinite list of letters whose indices fit in the interval. Such an image exists by Section 4. Write $u_j$ for the images of the letters there.

Choose a cyclic group of order $M$, a power of $p$ tending to infinity, with $M$ greater than the interval length plus $k$. Form $P^{\mathbb Z/M}\rtimes C_M$, where the generator acts by shifting a function $v(s)$ to $v(s+1)$. Map $t$ to that shift and $x$ to the function with value $u_j$ at each position $j$ of the interval and identity on the remaining positions. The image of $x_j$ at coordinate $s$ is now the stored value at $s+j$.

In a coordinate containing a full block of $k$ letters the displayed words for $H$ therefore have kernel $Y_m$. In every other coordinate there is at least one blank endpoint, because the gap has length at least $k$. Those coordinates kill $H$. There is a full block at position zero, so the joint restriction has exactly the required kernel.

Any word of nonzero $t$-exponent is eventually detected by the cyclic quotient. Any nonidentity word of exponent zero is eventually detected at coordinate zero by the fixed-interval assertion of Section 4 and its inclusion in the enumeration. Intersecting the kernels through stage $m$ makes the chain descending, preserves $p$-power index and proves (1).

## 6. Returning to the matrix

Replace each group element in the [original equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L7-L35) by its image. Right translations by $H$ preserve each left coset of its image in $F/P_m$. Each coset carries exactly the action on $H/Y_m$. Both kernel dimension and sheet count are multiplied by the number of cosets. Thus the normalized nullities agree at every level, including the original lower bound at each term of the large chain. The embedding is independent of the chain. It also transfers the small positive limits for every tolerance without another change to the matrix.

Rank zero has only the trivial group. In rank one the group algebra is a Laurent polynomial ring over the field. By Smith normal form, each nonzero diagonal factor contributes at most a constant to kernel dimension on a cyclic quotient of order $n$. Indeed, up to a monomial unit it is a polynomial $f$ and the kernel dimension is the degree of $\gcd(f,X^n-1)$, even with repeated roots. The other columns contribute $n$ each. Along a residual chain $n$ tends to infinity. The limit is therefore independent of the chain. This proves minimality.

This is a written extension. [Finite checks](Checks.md) test the embedding, index normalization and the risk of taking a normal core. They do not substitute for the separation proof.

## 7. Other chains and the scope of the reduction

The same embedding also works without the prime-power requirement for an arbitrary descending residual chain of finite-index normal subgroups. Use all finite groups of order at most $n$ in defining $C_n$ and take $n_m$ at least the order of the given vertex quotient. All simultaneous approximation arguments use finite products. In the graph-of-groups argument the vertex-faithful quotient can be any finite group. Its finite-index free kernel still has characteristic finite-index subgroups detecting every nonidentity element. The cyclic quotients and the final periodic shift can still have prime-power order. This transfers the full sequence of normalized nullities also in the case where convergence is not known in advance.

One can synchronize finitely many prescribed chains on finitely generated free groups $H_i$. First take their free product. At stage $m$ map it into the free product of the finite quotients $H_i/Y_{i,m}$. Each nonidentity word has nontrivial image eventually by free product normal form. The target is residually finite by the injection of factors into the direct product and Section 2. Take a finite image retaining all factors and the surviving members of the first $m$ words, then intersect kernels through $m$. This gives exactly the requested intersections with each $H_i$. If all indices are powers of the same prime, the proof gives a chain with that property. Apply the two-generator construction once to this free product.

Consequently the question of convergence along **all** residual chains on finitely generated free groups reduces to rank two. The same holds for existence of a transcendental limit along prime-power chains on such groups. This reduction does not settle either question and does not address arbitrary finitely generated groups.
