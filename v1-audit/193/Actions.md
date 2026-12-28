# Note 193 · How much of one approximate action is needed?

**Theorem 1.1 still follows after dropping one family of tests.** Drop all the type-3 commutation checks in [Proposition 7.1][paper]. The remaining relations still force more than 73% of points to be fixed at the paper's tolerance. The proof uses the original [Theorem 6.1][count]. It also gives an independent route from the exact finite set in [the soficity proof][table] to a contradiction, without reading the values assigned to type-3 generators as such. No failure of either main conclusion was found.

## One assignment per edge

Use the [paper's right actions][path]. In Lean's convention invert all the assigned permutations to reverse composition as in [the formal proof][reverse]. On $n>0$ points write $a$ for the fraction moved by $\tau^2$, $h$ for the **mean** fraction failing the triangle equations, and $b_i$ for the mean commutation error of the type-$i$ edges over triangle incidences. Put $P$ equal to all points of period exactly two under $\tau$, and $r=119/1024$. We obtain

$$
r |P| \le 2n(h+b_1+b_2).
$$

If $P$ is empty this holds directly. Otherwise apply the [full-pair correction](README.md) to types 1 and 2 only. For each permutation, the number of arrows lost on $P$ is at most its commutation failures on the original set. This includes exits into fixed points and longer cycles. Keep the third permutation $s$ raw for now. Over all triangles, starting on $P$, the mean **count** of failed products is at most $n(h+b_1+b_2)$, by charging a first changed arrow along each corrected prefix. The two corrected arrows keep every prefix inside $P$.

For a given type-3 edge all its incident triangles must use one permutation. Each incident triangle $g$ has a corrected prefix $A_g$ on $P$, commuting with $\tau$. Its desired third map is $T_g=A_g^{-1}\tau^{\varphi(g)}$ on $P$. By reindexing through $A_g$, its failure count equals the disagreements of $s|_P$ with $T_g$. Complete the partial bijection consisting of the arrows of $s$ inside $P$ to a permutation $Q$ of $P$. This preserves every existing agreement with every $T_g$.

Form the bipartite multigraph with input pairs on the left and output pairs on the right. Each arrow $x\mapsto Q(x)$ joins its two corresponding pairs. Every vertex has degree two, so alternate red and blue along each even cycle, including cycles of two parallel edges. Each colour is a perfect matching. Extend its chosen arrow on each pair to the unique map of that pair taking the partner to the partner. This gives two permutations $R,B$ commuting with $\tau$. For **every** commuting target $T$ on $P$ the unnormalized Hamming distances satisfy

$$
d(R,T)+d(B,T)=2d(Q,T).
$$

Indeed each chosen arrow contributes either two agreements or none, and each original arrow is chosen once across the two colours. Sum over the incident triangles and take the better colour **once for this edge**. This controls the total even when no colour works separately for every triangle. For example, with pairs $01,23$, $Q=(1\ 3)$ disagrees twice with each of the targets $1$ and $(0\ 2)(1\ 3)$. Every pair-preserving permutation disagrees four times with at least one, since it either exchanges the pairs or keeps them.

The resulting permutations give the [doubled sheets][path] with $N=|G||P|/2$. Each distinct failed lift contributes two point disagreements and at most two units to $M+D$. Hence $rN\le M+D\le |G| n(h+b_1+b_2)$ as claimed. The [separate union estimate](Union.md) removes the factor two in the displayed bound on $r|P|$. This improvement is optional.

## The actual multiplication table

Use one map $\sigma$ from [the definition][def] at tolerance $\epsilon$. In the [presentation][relation], abbreviate the three edge elements of a triangle by $u,v,w$, and the marked element by $z$. Use the permutations

$$
\tau=\sigma(z),\qquad s_1=\sigma(u),\qquad s_2=\sigma(v),\qquad s_3=\sigma(w^{-1})^{-1}.
$$

This third choice is consistent across all triangles of one edge. In particular it does **not** assume that the map preserves inverses. On every [type-3 coset][coset] the third coordinate runs through the whole field. At least half the incident triangles therefore have $\varphi=0$. Any one of these gives $w^{-1}=uv$, so $w^{-1}$ already belongs to [the paper's finite set][table], even if the current triangle is lit.

* For an unlit triangle, the single product test for $(u,v)$ gives error at most $\epsilon$ after multiplying on the right by $s_3$.
* For a lit triangle, $uv=zw^{-1}$. Both $(u,v)$ and $(z,w^{-1})$ are tested against **the same value** of $\sigma(uv)$. This gives error at most $2\epsilon$. Exactly [one eighth][lit] are lit, so $h\le9\epsilon/8$.
* The tests for $(1,1)$ and $(z,z)$ give $a\le2\epsilon$. Comparing both orders of $(z,u)$ and $(z,v)$ gives $b_1,b_2\le2\epsilon$ each. No type-3 centrality estimate is used.

The inputs all lie in the stated finite set. The definition tests every pair of inputs there even if the product is outside it. Coincident names pose no problem because $\sigma$ is a function on group elements. Each new corrected permutation is used solely in the count, with no claim that the corrections define a group map.

Since $|\operatorname{Fix}(\tau)|=n(1-a)-|P|$, the resulting minimum fixed fractions are

| Source of lower bound | Relations at $1/200$, omitting type-3 commutations | One map at $1/600$ |
|---|---:|---:|
| Theorem 6.1 alone | $17537/23800$ | $10111/11900$ |
| With the union estimate | $20609/23800$ | $32957/35700$ |

The original dimension bound already gives a contradiction for every $\epsilon<119/10853$, since $1-2\epsilon-2(41/8)\epsilon/r>\epsilon$. The [independent nontriviality proof][nontrivial] is essential to apply the upper bound $\epsilon$ on fixed points. With exact finite actions the same inequality forces $\tau$ to be the identity, including on cosets of any finite-index subgroup. These are the two conclusions used in [the main proof][main].

## Checks and limits

Run `python3 -I -B actions.py | diff -u actions.log -`. The [replay](actions.py) checks the two-colour decomposition on all permutations up to eight paired points, the distance formula directly through six points, and all 40,320 possible third permutations in a mixed-cycle example with four incident triangles and sampled prefixes. It also checks the numerical thresholds and samples translations of the third coordinate for one half-set. See [output](actions.log). The arbitrary-size argument, finite-set inclusion and transfer to the group are written proofs. This check assumes the upstream dimension bound and does not claim optimal constants or a fresh Lean build.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/sofic.tex#L6-L35
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L4-L11
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations.lean#L82-L116
[path]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L24-L45
[reverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/SoficApproximations.lean#L50-L56
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Definitions.lean#L31-L36
[relation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L4-L18
[coset]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/complex.tex#L72
[lit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/count.tex#L62-L65
[nontrivial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/tex/extension.tex#L48-L57
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Main.lean#L19-L30
