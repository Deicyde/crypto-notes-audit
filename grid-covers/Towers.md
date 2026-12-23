# Note 195 · Every intermediate limit once the composite covers may be irregular

**Written extension of finding 55.** Keep the paper's free group, field and matrix. Let $L\ge1$ be the limit on its large congruence chain. **Every real number in $[0,L]$ occurs as a limit** if regularity is required at each successive step but the composite cover over the original base may be irregular. One can require all of the following at once.

* Each step is a connected regular cover of degree $p$.
* Every finite stage has a permutation group on its sheets of order a power of $p$.
* Every nonidentity word eventually fixes **no** sheet. In particular the tower has trivial intersection, and even the shortest nontrivial closed walks without backtracking tend to infinity in length.

Alternatively, each value can be attained with every nonidentity transition, including every composite down to the base, **irregular**. In that version the degrees are powers of $p$.

This includes transcendental limits. It does **not** settle the [question recalled in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L20-L25) for residual chains in its stated sense. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L7-L13) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L34-L45) require every subgroup to be normal in the original group. Normality is not transitive. The distinction in [the original example](Covers.md) matters even when the regularity of single steps, the prime degrees and the local tree limit are retained.

## 1. The precise inputs

Write $H$ for a finitely generated nonabelian free group with a chosen free basis and $M$ for any finite matrix over its group algebra in characteristic $p$. The proof uses two descending chains $A_i,B_i$ of normal subgroups of $p$-power index with trivial intersections and with normalized nullities tending respectively to $L>0$ and $0$. These are exactly the first two chains in [the paper's proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125). The [formal explicit chains](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L114-L123) give them over the construction field. The [change of scalars](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L126-L142) gives them for the corresponding matrix over every field of characteristic $p$. Use the appropriate $L$ for the chosen matrix. The proof below works with that matrix unchanged.

For a finite-index subgroup $Y\le H$ use the transitive set of sheets $Y\backslash H$ with right translations $Yg\mapsto Yg\gamma$. Write $\nu(Y)$ for the dimension of the kernel of the induced matrix divided by the number of sheets. This extends the [quotient-group formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L19-L32). For any finite action, transitive or otherwise, use the same definition divided by the size of the set. For a disjoint union this gives the size-weighted mean.

Call a subgroup admissible here when the permutation group of its coset action is a $p$-group. Equivalently it contains a normal subgroup of $H$ of $p$-power index, since the action kernel is the intersection of all conjugates of $Y$. Intersections of admissible subgroups are admissible, by mapping into a product of finite $p$-groups.

## 2. Monotonicity and a limit attached to a finite cover

If $V\triangleleft U\le H$ and $[U:V]$ is a power of $p$, left translation by $U/V$ on $V\backslash H$ commutes with right translation. Its orbits give $U\backslash H$. The fixed vectors in the kernel at $V$ are therefore exactly the lifted kernel at $U$. The [fixed-vector argument of Lemma 3.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L37-L45) gives $\nu(V)\le\nu(U)$. The same inequality holds for any two nested admissible subgroups. Work modulo a normal subgroup of $H$ of $p$-power index contained in the smaller one and refine the inclusion in the resulting finite $p$-group by normal steps of index $p$. Such a refinement exists because a proper subgroup of a finite $p$-group is strictly contained in its normalizer. To see the latter fact, let the subgroup act on the cosets by left multiplication. The number of fixed cosets is divisible by $p$ and at least one, and equals the index of the subgroup in its normalizer.

Conversely, a normal step of index $p$ from an admissible subgroup again gives an admissible subgroup. Indeed let $V\triangleleft U$ be this step and $D\triangleleft H$ a normal subgroup of $p$-power index inside $U$. Then $V\cap D$ is normal in $D$ of index at most $p$. Intersect its finitely many $H$-conjugates, still normal in $D$ and each of $p$-power index there. The resulting subgroup is normal in $H$ with $p$-power index and lies in $V$.

For an admissible $Y$ define
$$
\lambda(Y)=\lim_i \nu(Y\cap A_i).
$$
The limit exists by monotonicity and nonnegativity. We have
$$
\lambda(H)=L,\qquad
\frac{L}{[H:Y]}\le\lambda(Y)\le\nu(Y),\qquad
\lambda(Y\cap A_j)=\lambda(Y).
$$
The lower bound follows by lifting solutions from $A_i$ and using $[A_i:A_i\cap Y]\le[H:Y]$. The last equality follows by dropping finitely many terms. The quantity $\lambda$ is also nonincreasing under admissible refinements.

For each $i$, the product action on $(Y\backslash H)\times(A_i\backslash H)$ has normalized nullity exactly $\nu(Y\cap A_i)$. Each orbit has a representative $(Y,A_i g)$, with stabilizer $Y\cap A_i$ by normality of $A_i$. Hence all orbits are isomorphic. This observation allows us to estimate changes in $\lambda$ by counting changed edges **before** taking any intersections.

## 3. A small change in the matchings costs little in $\lambda$

Expand each entry of $M$ in the free basis and let $C$ be the sum of the lengths of the reduced words in these finite supports, counting appearances in different entries separately. On two actions on the same finite set suppose each basis permutation differs on at most a fraction $\delta$ of the points. The same is true of each inverse. A word of length $l$ differs on at most a fraction $l\delta$, by tracing the first disagreement and using bijectivity of each prefix. Its two permutation matrices differ in at most that many rows as a fraction of the total. Rank subadditivity over the entries and words shows that the normalized nullities differ by at most $C\delta$.

Taking products with the same action on $A_i\backslash H$ leaves the disagreement fractions unchanged. Consequently, when a connected action is obtained by changing a fraction at most $\delta$ per generator in a disjoint union of copies of another connected action, the two values of $\lambda$ differ by at most $C\delta$. This follows from the product formula in Section 2 at every $i$ and then passage to the limit.

For the [original grid matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L112-L122) one can use the smaller constant 1 when just one free rectangle generator changes. It occurs only in one equation row, and that entire row of blocks changes on at most a fraction $\delta$ of the sheets. The general finite constant suffices below.

## 4. Reaching a given low cover by small steps

**Claim.** From an admissible subgroup $Y$ of index $D$ one can reach a subgroup of $Y\cap B_j$ by finitely many successive normal steps of index $p$, each decreasing $\lambda$ by at most $C/D$.

First consider a homomorphism $\chi:U\to\mathbb F_p$ from a current subgroup $U\le Y$. The graph of $U\backslash H$ has one directed edge labeled by each basis generator out of every vertex, with the reverse traversal labeled by its inverse. A word is a loop at $U$ precisely when it belongs to $U$. Choose a spanning tree of the underlying graph, keeping loops and parallel edges distinct. Contracting that tree gives a free basis for $U$ consisting of walks to one nontree edge, across it and back through the tree. This follows also by recording the nontree traversals of reduced loops and cancelling inverse pairs.

Thus $\chi$ is a sum of finitely many homomorphisms $\chi_e$ supported on single nontree edges, assigning to a loop its signed number of traversals of $e$ times a scalar in $\mathbb F_p$. To enter $\ker\chi$ it suffices to enter all the $\ker\chi_e$. Process them one at a time. If the current subgroup is $T\le U$, replace $T$ by $T\cap\ker\chi_e$, skipping the operation if the restriction is zero. Every nontrivial step has index $p$ and is normal in $T$.

Here is its action explicitly. Take $p$ copies of $T\backslash H$, indexed by $\mathbb F_p$. Add the assigned scalar to the copy index whenever a directed basis edge projects to $e$ in $U\backslash H$, subtracting it on reverse traversal. This is a permutation action, since these shifts are bijective on each fiber. Loops at $T$ act on the new index by $\chi_e|_T$. A nonzero restriction is surjective, so the new action is transitive and the stabilizer is exactly $T\cap\ker\chi_e$. Of the $[H:T]$ edges of that generator in the old action, exactly $[U:T]$ project to $e$. Thus the changed fraction in the disjoint union is $1/[H:U]\le1/D$, **even after earlier edge restrictions have increased the number of sheets**. Section 3 proves the required bound.

Finally $Y/(Y\cap B_j)$ is a finite $p$-group. Take a succession of index-$p$ normal steps down to the trivial subgroup of that quotient. At each stage the subgroup already reached lies in the required current term. Restrict the next homomorphism to $\mathbb F_p$ to the subgroup actually reached and apply the preceding procedure there. The procedure can impose extra conditions but always ends inside the next required term. This proves the claim.

## 5. Obtaining the prescribed real limit

Start at any admissible $Y_0$ and choose $0<t\le\lambda(Y_0)$. Starting at $H$ gives all $t\in(0,L]$. Suppose the current subgroup is $Y$ with $\lambda(Y)\ge t$. At stage $m\ge1$ put $\varepsilon=2^{-m}$.

1. Choose $i\ge m$ so large that $U=Y\cap A_i$ has $C/[H:U]<\varepsilon$ and $\nu(U)<\lambda(Y)+\varepsilon$. This is possible by the definition of $\lambda$ and because the indices of the residual chain $A_i$ tend to infinity in the infinite group $H$. Refine from $Y$ to $U$ by normal steps of index $p$. Their endpoint values of $\lambda$ agree, so all intermediate values agree as well.
2. Choose $j$ with $\nu(B_j)<t$. By Section 4 there is a finite descent from $U$ to a subgroup of $B_j$, with each drop in $\lambda$ below $\varepsilon$. At the end $\lambda\le\nu(B_j)<t$. Keep only the steps before the first drop below $t$, ending at $Y'$ with $t\le\lambda(Y')<t+\varepsilon$.
3. Continue from $Y'$. Omit any repeated levels.

All retained normalized nullities are at least $t$. At the end of step 1 of the next stage they are at most $t+2^{-m}+2^{-(m+1)}$. Monotonicity therefore gives limit $t$ along the entire tower. The inclusion in $A_i$ at arbitrarily late stages guarantees infinitely many strict steps. Since $A_i$ is normal, any fixed nonidentity word is eventually absent from every conjugate of every retained subgroup. This gives the stated uniform absence of short loops. For $t=0$ use $Y_0\cap B_i$ and refine the intervening inclusions by normal index-$p$ steps, squeezing by $\nu(B_i)$.

This is an existence result. It does not assume an effective procedure to compare an arbitrary real $t$ with a limiting nullity.

## 6. Making every map irregular instead

Let $T_m$ be a tower just constructed, beginning at $H$ or at a specified admissible prefix $Y_0$. From a chosen $T_m$ take a much deeper $T_n$ with a nontrivial triple commutator of $T_m$ outside $T_n$. Such an element exists. Positive powers of two distinct free generators lie in $T_m$ and still freely generate a nonabelian free subgroup, so their commutator does not commute with the first power. The trivial intersection then supplies $n$.

If $T_n$ is not normal in $T_m$, retain $T_n$ itself. Otherwise the finite $p$-group $T_m/T_n$ has noncentral commutator subgroup. It has a nonnormal cyclic subgroup. Indeed if every cyclic subgroup were normal, conjugation on each of them would take values in an abelian automorphism group. The commutator subgroup would centralize each element. Take the inverse image of such a nonnormal subgroup. In either case there is an admissible $R$ between $T_m$ and $T_n$ that is not normal in $T_m$.

Repeat starting at $T_n$. Each new $R$ is nonnormal even in the smaller $T_m$ contained in every earlier retained subgroup. It therefore cannot be normal in any of those earlier subgroups either. The normalized nullities remain squeezed by the old endpoints, and the uniform absence of short loops persists. In the graph language all maps from newly retained levels down to earlier retained levels, including the starting level, are irregular. This makes no claim about maps within an already prescribed prefix.

## 7. Starting with the actual 4,096-sheet cover

The [specific subgroup in finding 55](Covers.md) is admissible. The shift of the 2,048 positions and the localized flips generate a subgroup of $(C_2)^{2048}\rtimes C_{2048}$, a finite 2-group. For the original matrix over the field with 64 elements, its subgroup $Y_0$ therefore has
$$
\frac{L}{4096}\le\lambda(Y_0)\le\nu(Y_0)=\frac{577}{4096}.
$$

Every limit in $[0,L/4096]$ can be reached **from that very cover**, including by the irregular maps of Section 6. On the other hand, no admissible continuation of this prefix has limit at least one, by monotonicity. The upper bound here is for the original matrix before the [sixfold prime-field expansion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L84-L91).

For this example a [separate calculation at all congruence levels](Exact.md) gives $\lambda(Y_0)=(2L-1)/4096$. Thus the interpolation from this prefix reaches the entire interval up to that exact value. The general argument above needs only the bounds.

## 8. Why a power-of-$p$ sheet count alone is different

For a general matrix, permitting arbitrary composite permutation groups while retaining $p$-power sheet counts does not imply monotonicity. Over $\mathbb F_2$ take the one-entry matrix $1+g+g^2$ for a free generator $g$. It has nullity zero on every action by a finite 2-group. A vector in its kernel is fixed by $g^3$ and hence by $g$, which forces the vector to be zero. On four sheets let $g$ be a 3-cycle with one fixed point and another free generator be a 4-cycle. The action is transitive. The three cycled coordinates need only sum to zero and the fixed coordinate vanishes. The dimension is two. Thus the normalized nullity increases from zero to $1/2$.

Even that example can start a descending tower with 2-power sheet counts and no persistent short loops. Intersect its stabilizer $Y$ with the original normal chain $A_i$. The indices become $4[Y:Y\cap A_i]$, still powers of two, and the levels are contained in the $A_i$. This example concerns the unrestricted matrix lemma. It does not exhibit an increase for the grid matrix itself.

## The finite examples and their dimensions

For the finite tests use the paper's $h=p^3$ settings. Choose at most three distinct nonzero diagonal rectangles $(a_i,a_i)$ for the listed generator permutations $P_i$ and let every other free generator act trivially. Write $k=2h+1$ and let $m$ be the number of sheets. In these actions the exact kernel dimension is
$$
k^2 m-\sum_i(m-\#\text{cycles of }P_i).
$$

Indeed there are at least $k$ untouched rows and $k$ untouched columns. On each sheet interpolate their common $k$ by $k$ grid to a bivariate polynomial of degree below $k$ in each variable. The clean lines then agree everywhere with that polynomial, so every other line on that sheet also agrees by interpolation from its clean crossings. Each changed diagonal crossing imposes equality of its evaluation along the cycles of $P_i$. The evaluations at these distinct points can be chosen independently on each sheet, already using univariate polynomials in the first coordinate. This proves the formula, including on disconnected actions.

## Evidence and limits

Run **python3 -B towers.py** and compare [towers.log](towers.log). [The finite checks](towers.py) test the edge restrictions, product action, perturbation estimate and four-sheet distinction. For each of $p=2,3,5$ they check three sparse cyclic steps, fifteen comparisons after taking products with cyclic quotients and a tower of three retained levels with all three maps irregular. The finite nullities use the preceding exact dimension formula. The all-parameter interpolation and tower arguments are written proofs. They do not replace or modify the upstream Lean results for chains normal in the original group.
