# Note 194 · Does the homology test recover the chain equivalence?

**Yes for the inclusion used in Theorem 1.1.** [Lemma 4.1][lemma] says the inclusion of cellular chains over $\mathbb ZG$ is a chain homotopy equivalence. Lean’s [statement with the same label][looks] instead asserts [ordinary relative homology vanishes on every cover][definition]. The change raises a real question for Wall’s condition. An exact complex of abelian groups with a group action need not contract equivariantly. Here the universal cover is among the covers tested, and the construction has enough structure to recover the printed conclusion.

The [earlier coefficient review](../../proof-scope/Wall.md) checks the vanishing of third cohomology. The [cover tests](../../v1-audit/194/Covers.md) and [sphere comparison](../../v1-audit/194/Spheres.md) check the attachment. Here we recover a chain inverse to the **specific inclusion**, with a separate check on the singular operators used in Lean.

## The printed cellular inclusion

Let $p:U\to X$ be the universal cover and $V=p^{-1}L$, where $L$ is the [one-skeleton with the first four faces][split]. Use the [deck group][deck], identified with $G$ through the fundamental group. Use the induced CW structures on this pair. The argument only requires the preimage cover of $L$, which need not be its universal cover. Only two cells of the [filling][filling] lie outside $L$, the fifth two-cell and the unique three-cell. Upstairs the relative cells are all their lifts.

Apply `LooksLike` to $p$ and use the ordinary relative cellular homology theorem. Write $d:C_3(U)\to C_2(U)$ for the cellular boundary and $A=C_2(V)$. Vanishing in degree two says that for each $x\in C_2(U)$ there is a $y\in C_3(U)$ such that $x-dy\in A$. Vanishing in degree three says that $dy\in A$ implies $y=0$. Thus $y$ is **unique**. Write $s(x)=y$. Uniqueness makes $s$ additive and deck equivariant, since $A$ is invariant and $d$ commutes with the action. [Lean checks this implication](Retraction.lean#L204-L241) including $s(A)=0$ and $sd=1$.

Take $H_2=s$ and all other $H_i=0$. Then $P=1-dH-Hd$ is zero on degree three, maps degree two to $A$ by $x\mapsto x-ds(x)$, and is the identity below degree two. It commutes with $d$ and fixes the entire subcomplex. Corestricting $P$ gives the desired chain inverse. This argument only needs the ordinary comparison of relative homology groups. It requires no equivariant choice of a comparison isomorphism.

Thus the [paper’s applications][uses] of tensor and Hom with any coefficient module are justified. The chain homotopy identities survive these functors without any assumption of flatness. The conclusion is about chains. It does not give a homotopy equivalence $L\simeq X$ of spaces.

## How far do the actual singular filling operators go?

Lean’s [formal sums][formal] describe the singular chains $C_n$ of $U$. Let $A_n$ consist of [chains supported over $L$][chains]. A singular simplex with image there is exactly a simplex of the subspace after corestricting. The [cover condition][definition] gives the following [relative acyclicity][acyclic] in each degree. If $dz\in A$ then $z-dy\in A$ for some $y$. In degree zero this applies to every $z$.

A deck transformation acts on chains by postcomposing each simplex. The [composition, identity and boundary laws][boundary] give an additive group action commuting with $d$. The upstream [orbit construction][orbit] uses freeness of the deck action on singular simplices. By [taking zero representatives][represented] and applying [`exists_fills`][operators] in each degree we get additive equivariant maps $D_n:C_n\to C_{n+1}$ satisfying

$$
D(A)=0,\qquad dy-dDdy\in A.
$$

These are exactly the extra conditions in [the algebraic input](Retraction.lean#L17-L29), alongside the subcomplex and boundary identities. We write $d$ and $D$ without the degree where it is determined by the argument. Set $d=0$ on degree zero. Define

$$
z=x-Ddx,\qquad Hx=Dz,\qquad Px=z-dHx.
$$

The filling condition gives $dz\in A$, so choose $y$ with $z-dy\in A$. Then $Dz=Ddy$ and $Px=(z-dy)+(dy-dDdy)\in A$. Since $d^2=0$, we have $Hd=Dd$, hence $P=1-dH-Hd$. The [checked equations](Retraction.lean#L49-L114) give a chain retraction fixing $A$, equivariance of both maps, and $H^2=PH=HP=0$. In particular $A$ is the image of the equivariant projection $P$, so its invariance follows from these identities. For every positive-degree equivariant cocycle $\varphi$ vanishing on $A$, [Lean checks](Retraction.lean#L116-L129) that $\varphi H$ is an equivariant primitive vanishing on $A$, even with a coefficient group in a separate universe.

This last calculation concerns **relative** cochains. For the absolute $H^3(X;M)$ required by [D(2)][wall], the source also treats the vertices, edges and first four faces in [the filtration][filtration] and identifies the [singular cochains][cochains]. The chain retraction alone would not show vanishing on an arbitrary subcomplex.

## Two ways a shortcut could fail

* **Ignoring the action.** In degrees $2,1,0$ use $\mathbb Z\to\mathbb Z^2\to\mathbb Z$, with maps $z\mapsto(z,-z)$ and $(a,b)\mapsto a+b$. An involution acts by negation, swapping coordinates and the identity respectively. [The complex is exact](Retraction.lean#L142-L174). An equivariant section of the last map would lift $1$ to $(a,a)$, impossible. This tests the abstract inference from ordinary exactness. The modules here do not have the free orbit bases of the lifted simplices.
* **Using $D$ as the homotopy.** With trivial action take $d_0(a,b)=a$, $d_1(z)=(0,z)$, $D_0(z)=(z,z)$ and $D_1(a,b)=b$. Both filling identities hold with $A=0$, but $D_0d_0+d_1D_1$ sends $(1,0)$ to $(1,1)$. [The corrected $H$ works](Retraction.lean#L176-L202). The source uses the fillers to solve a cocycle equation and never assumes that they already form a chain homotopy.

## Scope of the three statements

I found no new discrepancy in the [numbered conclusions][main].

* [Theorem 1.1][statements] excludes all CW targets of dimension at most two. The [proof][end] transfers circle homology and the group along the hypothesized homotopy equivalence. There is no finiteness test on the target. The [CW and connectivity definitions][topology] allow arbitrary cell sets in the stated universe. For the larger-universe reduction see [the prior argument](../../proof-scope/Wall.md).
* For Theorem 1.2 the [conjugation action][module] is $r\mapsto grg^{-1}$. The two minima concern that module and normal generation inside the fixed free group. [Deficiency][deficiency] separately considers every finite presentation up to isomorphism. Numbering relators permits repetition, which cannot increase deficiency. The lower bound goes through the arbitrary presentation, independently of deleting one relator.
* For Theorem 1.3 the [tower][tower] uses a retraction from an edge-and-cell presentation. The section preserves the order-two element and the retraction sends it back. Its image of a finitely generated perfect subgroup is again finitely generated and perfect. This step imposes no one-vertex or finite-presentation hypothesis on the candidate complex.

## Replay and limitations

Run `sh replay.sh` in this directory under Lean 4.34.1 with `LEAN_PATH` set by the [pinned Mathlib environment][pin]. [Retraction.lean](Retraction.lean) imports only two algebra modules. [The runner](replay.sh) rejects placeholders and warnings and compares 13 axiom reports to [expected.log](expected.log). See [verified.log](verified.log) for a separate replay.

The Lean proofs concern general graded abelian groups with the specified actions, boundaries and fillings, the special cellular algebra and the two tests. Matching the hypotheses to the upstream files, using ordinary cellular homology for the lifted CW pair, and the theorem-level comparisons are written arguments. The replay does not import or rebuild the upstream topology project.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/intro.tex#L3-L45
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/complex.tex#L15-L23
[uses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/theorems.tex#L7-L15
[looks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex.lean#L79-L105
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex/LookingFlat.lean#L16-L18
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex.lean#L22-L26
[deck]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Covers/Deck.lean#L43-L50
[filling]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Cells/FillingASphere.lean#L12-L46
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/FormalSums.lean#L74-L104
[chains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/Chains.lean#L108-L125
[acyclic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/Chains.lean#L130-L175
[orbit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/LocalCoefficients.lean#L32-L63
[represented]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/LocalCoefficients.lean#L67-L88
[operators]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/LocalCoefficients.lean#L125-L133
[boundary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/Chains.lean#L57-L66
[wall]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Topology.lean#L90-L119
[filtration]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Complex/LookingFlat.lean#L27-L48
[cochains]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Background/Homology/LocalCoefficients.lean#L139-L157
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Statements.lean#L17-L35
[end]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Theorems.lean#L17-L51
[topology]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Topology.lean#L16-L62
[module]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Groups.lean#L56-L90
[deficiency]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Gap.lean#L53-L96
[tower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Tower.lean#L15-L26
[pin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lake-manifest.json#L4-L12
