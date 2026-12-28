# Note 195 · Do the two complexes have the same homology?

**They cannot even have the same third Betti number on the base, for any lift of the matrix.** The [printed proof][cw] attaches one three-cell per column. In the [simplicial construction used in Lean][build], the third Betti number per sheet exceeds the entire number of columns, even over the rationals. We checked whether the extra classes could account for the claimed difference between chains.

They cannot. On the specific simplicial witness, **the entire change in both normalized Betti numbers comes from elementary abelian $p$-torsion in integral second homology**. Its rank is exactly the original matrix nullity before normalization. This independently recovers the differences required by [Corollary 6.1][claim]. The corollary specifies neither the absolute numbers nor the integral homology.

## What survives the change of complex

Fix the $a$ by $b$ matrix $M$ over the prime field group algebra. In a finite normal cover let $Q$ be the sheet group, $D=|Q|$ and $k_Q$ the nullity of the induced matrix over $\mathbb F_p$. Use the [specific short equations][sys] in the proof of existence, with $n$ names and $e$ equations per sheet. Write $T$ for their **integer** matrix with the three signs $+,-,+$, adding entries when positions coincide. It has $eD$ rows and $nD$ columns.

We reduce the integral boundary from tetrahedra to triangles. A dimension calculation over fields alone would miss the distinction between torsion of order $p$ and $p^2$.

1. Each lifted equation has [74 tetrahedra][cells]. Replace the first column by the signed sum of all 74. The first coefficient is $1$, so this is an invertible integral operation. By [telescoping][sum] the new boundary is the alternating sum of its three cuff spheres, each the oriented boundary of a tetrahedron. The signs give an integer identity, also checked directly below.
2. Each other column has a designated [entrance triangle][pivot]. It contains an inner vertex identifying the lifted equation. Even after identifying all three cuffs, in order of increasing depth the 73 entrance rows have diagonal entries $\pm1$ and zero entries in later columns. This gives a triangular integer block of determinant $\pm1$ per equation. Those rows vanish on every signed sum. Eliminate the block without changing the signed sums.
3. Each cuff is now indexed by a sheet and a name, with the [right translation prescribed in the short system][lift]. Its four triangles are disjoint as basis elements from those of other sheet-name pairs. Each cuff boundary is primitive, so these boundaries extend to an integral basis of the remaining triangle group. Repeated cuffs contribute with multiplicity. The rest of the boundary matrix is $T^{\mathsf t}$ with extra zero rows. The [additional triangles][extra] impose no new columns.

Thus the torsion of the boundary cokernel is the torsion of $B=\operatorname{coker} T^{\mathsf t}$. All of it lies in $H_2$, since the quotient by $H_2$ embeds in the free edge group. At each sheet $g$ the [addition relations][sys] give

$$
[g,v]+[g,w]=[g,v+w].
$$

The names form a vector space over $\mathbb F_p$, so $p[g,v]=0$ for every generator. This holds even after imposing all other relations. The dual of $B$ over $\mathbb F_p$ is exactly the space of solutions of $T$ modulo $p$. The [two inverse constructions][inverse] identify it with the kernel of $M$ on this cover. In particular

$$
\operatorname{Tor} H_2 \cong (\mathbb Z/p)^{k_Q},
\qquad b_3(\mathbb Q)=(e-n)D,\qquad b_3(\mathbb F_p)=(e-n)D+k_Q .
$$

The rational formula uses full row rank of $T^{\mathsf t}$ over $\mathbb Q$, since $B$ is finite. For degree two, $H_1$ is free abelian because the cover has free fundamental group. Universal coefficients therefore give $b_2(\mathbb F_p)-b_2(\mathbb Q)=k_Q$. Euler characteristic multiplies by $D$ and the base free group of rank $r$ gives $b_1=1+D(r-1)$. Both rational Betti numbers per sheet are constant. This agrees with the [formal count][count] and the [final use of the offsets][use].

How large is the discrepancy? The [positive limit][limits] requires $b>0$. The zero limit requires $a\ge b$ since every nullity per sheet is at least $b-a$. In the construction, $n=p^{b|\Omega|}\ge 2^b$ because the word set contains the identity, and $e\ge n^2+a$. Hence $e-n>b$. The paper's third Betti number is at most $bD$ over **any** field.

## A difference that adding spheres cannot remove

Even the power of $p$ killing torsion can differ at **every** level for one fixed allowed lift. Fix any $s\ge2$. In the [printed matrix][matrix] after [prime-field expansion][basis], choose integer representatives of the constant-term blocks $+I,-I$ congruent to the indicated signs modulo $p^s$. Thus setting all degree-zero unknowns on both sides to the same constant vector and all higher coefficients to zero solves the lifted equations modulo $p^s$ on every cover. Shifts and inversion preserve constants. This gives six solutions independent modulo $p$ for the [degree-six field extension][setting].

We can simultaneously make the lifted boundary injective over the rationals, keeping the original support. In the bipartite support graph of the prime-field matrix any set of columns has at least as many neighboring rows. Otherwise every cover has nullity per sheet at least the positive deficiency, contradicting the zero limit. Match the columns to distinct rows by Hall's theorem. At a prime different from $p$, require coefficient one on one supported group element in each matched entry and zero on all other coefficients. The Chinese remainder theorem allows this together with the preceding requirements and the original reduction modulo $p$. The matched minor on every cover then reduces to a permutation matrix.

In Smith form the six independent reductions of solutions modulo $p^s$ require at least six nonzero diagonal factors divisible by $p^s$. Indeed a coordinate whose factor has smaller valuation must reduce to zero modulo $p$. The [paper's second homology][cw] therefore contains $(\mathbb Z/p^s)^6$ on every such cover. No wedges of spheres can supply this torsion to the formal construction. This conclusion concerns one allowed lift for each $s$. The failure of equality of the third Betti numbers above holds for all lifts.

This difference can be detected by an operation on mod-$p$ homology itself. The connecting map $H_3(-;\mathbb F_p)\to H_2(-;\mathbb F_p)$ for coefficients $\mathbb Z/p\to\mathbb Z/p^2\to\mathbb Z/p$ has rank $k_Q$ in the formal construction and **at most $k_Q-6$** in this lift. In Smith coordinates one takes a cycle modulo $p$, lifts it, divides its boundary by $p$ and reduces again. Each factor divisible by $p$ exactly once contributes rank one. Multiples of $p^2$ and zero columns contribute nothing. This explains why equality of the two changes in Betti numbers does not require identical homology operations.

## Checks and limits

[The checker](integral.py) enumerates all five partitions of the three cuff labels, checks the integral boundary and unit pivots, and uses the [binary field arithmetic](graph.py) to build a matching and a lift of the full matrix for $p=2$, $s=3$. It checks all 2,415,616 supported entries, the matched minor modulo three and six constant vectors modulo eight. See [the output](integral.log). [Torsion.lean](Torsion.lean) proves the exponent bound for any integral presentation containing the displayed addition relations. The topological argument, Smith reduction and comparison of the two constructions are written proofs. We did not rebuild the upstream development or construct the enormous full simplicial cover.

~~~sh
python3 -B integral.py | diff -u integral.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Torsion.lean | diff -u Torsion.log -
~~~

Use the matching Mathlib on LEAN_PATH. [The Lean log](Torsion.log) records the axioms used.

[cw]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/consequences.tex#L5-L11
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti.lean#L18-L42
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L38-L49
[sys]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Systems.lean#L70-L89
[cells]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Pants.lean#L37-L48
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Pants.lean#L64-L91
[pivot]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Pants.lean#L93-L117
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Homology.lean#L26-L42
[extra]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Complex.lean#L69-L79
[inverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Systems.lean#L91-L122
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Betti/Homology.lean#L159-L179
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L34-L42
[limits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L22-L31
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L20-L35
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Scalars.lean#L48-L81
[setting]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L84-L91
