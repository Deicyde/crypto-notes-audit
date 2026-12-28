# Note 194 · How much of dimension two is visible on the actual space?

**Theorems 1.1–1.3 survive.** There are two different vanishing statements in [the final proof][proof]. The universal cover and local coefficients enter Wall's condition in degrees **above two**. The obstruction to replacing the space by a 2-complex uses **ordinary** homology in degree two. Could the formalization have silently required the latter to vanish on every cover, or proved it only for trivial coefficients when it actually needed more?

We tested the unmodified twelve-cell space $X$. The distinction is detectable, with sharp thresholds.

* With rational local coefficients of dimension at most **four**, $H^2$ always vanishes. In dimension **five** we exhibit $H^2$ of dimension **three**. Thus the cohomological dimension of this space is exactly two, even when tested only with rational local systems.
* On connected finite covers the first possible nonzero $H_2$ occurs at **eight sheets**, where its rank is **five**. We determine exactly when it vanishes at any degree.
* On every connected finite cover where it vanishes, the obstruction and the one-generator gap both persist. The two minima for the restricted presentation are $4d$ and $4d+1$ at degree $d$.

These are audit deductions. The [formal statements][main] concern the base space and its group. The universal coefficient quantifier in [Wall's condition][wall] applies to third cohomology. The [earlier comparison](../../audit-dec27/wall194/README.md) explains why the all-cover test is **relative to the preimage of $L$**. No change to the attaching map or the relators is involved here.

## What the chain calculation really cancels

Write $L$ for the one-skeleton with the first four faces of the [presentation][words]. In the [cellular splitting][split] the third cell cancels the cycle with fifth coordinate one. Restricting this splitting to any subgroup of $G$ preserves it. In particular it works both for cochains with any local system on $X$ and for integral chains of any cover. The remaining complex is the one above $L$. There can still be degree-two classes there. Also, integral $H_2$ in every cover is free abelian, being the kernel of the remaining differential on free abelian groups.

Let $M$ be a rational representation of $G$ of dimension $n$. For a group or an element $S$, put $f_S=\dim M^S$. Use the [two finite groups and their identifications][graph]

$$
 A=\langle a,b\rangle,\quad B=\langle u,v\rangle,\quad
 u=ab^{-1},\quad z=(uv)^3=tat^{-1}.
$$

A one-cocycle assigns vectors to the five edges, extended along words by $D(gh)=D(g)+gD(h)$. Vanishing on the relators makes this descend to $G$, since the rule then kills their normal closure. On a finite group every such derivation has form $x-gx$ by taking $x$ equal to the average of $D$ over the group. Use parameters $x,y$ for $A,B$ and $p=D(t)$. The only conditions left are

$$
 x-y\in M^u,\qquad p+tx-y\in M^z.
$$

Indeed the second condition equates the two values at $ta=zt$. Conversely these two equalities suffice by the presentation. The three parameters $x,x-y,p+tx-y$ vary freely in the indicated spaces, with $x$ arbitrary in $M$. Two triples give the same derivation precisely when $x,y$ differ from the previous choices by $A,B$ invariants respectively and $p$ is unchanged. Thus the space of cocycles has dimension $n+f_u+f_z-f_A-f_B$. Subtract $n-f_G$ for the principal derivations. Since $\chi(X)=0$, $H^0$ has dimension $f_G$ and $H^3$ vanishes, we obtain

$$
 \dim H^2(X;M)= f_u+f_z-f_A-f_B=n-f_B-c,\qquad c=(n-f_u)/2.
$$

For the last equality $f_z=f_a$ by conjugacy and $f_a-f_A=c$. To see the latter, split off $M^u$ by averaging. Its $a$-fixed part is exactly $M^A$. On the complement $u-u^{-1}$ is invertible and swaps the two $a$ eigenspaces since $a$ inverts $u$. They therefore have the same dimension.

## Why five is minimal over the rationals

If $z$ acts trivially, then so does $a$. The braid forces $b=1$, hence $u=1$ and then $v=1$ as operators. The formula gives zero. Otherwise the negative eigenspace of $z$ is nonzero and stable under $B$. In $B$ there are elements $i,j$ with $i^2=j^2=z$ and $ij=zji$, verified explicitly in [the matrix check](local.log) using the faithful degree-eight action below. On that eigenspace these are quaternion operators. For nonzero $w$ the four vectors $w,iw,jw,ijw$ are independent over the rationals. Multiplying any proposed relation by the conjugate quaternion gives the sum of the four squared coefficients times $w$.

This rules out dimensions below four. At dimension four it forces $z=-I$, hence $a=-I$. As $a$ commutes with $b$, the braid gives $a=b$, forcing $u=v=I$ and contradicting $z=-I$.

For dimension five take the degree-eight permutations $u,v$ from [the action](README.md). Restrict them to the four vectors $e_h-e_{zh}$ for $h=0,3,6,2$ in that order and append a trivial coordinate. Take $a$ to be the negative of the five-dimensional permutation matrix that exchanges coordinates one and two, $b=u^{-1}a$, and

$$
 t(x_1,x_2,x_3,x_4,x_5)=(x_1+x_2,x_3,x_4,x_5,x_1-x_2).
$$

Now $z$ negates exactly the first four coordinates. The map $t$ carries the eigenspaces of $a$ to those of $z$. The [explicit matrices](local.log) satisfy all five relators. Here $f_B=1$ and $c=1$, giving $5-1-1=3$. As an independent check, [local.py](local.py) evaluates the derivation on each relator coefficient by coefficient. On $L$ the differential from 25 to 20 rational coordinates has rank 17, so the cokernel has dimension three. The fifth face adds no independent equation. The chain splitting gives the same $H^2$ on $X$.

## Which covers retain the homology of a circle?

Take $M=\mathbb Q^\Omega$ for the transitive action of $G$ on the $d$ sheets. Cochains with this permutation module are ordinary rational cochains on the cover, by assigning one coordinate to each lift of a cell. Thus $f_B$ counts $B$-orbits, and $c$ counts three-cycles of $u$. The formula above adds a contribution $r=m-1-c'$ from each $B$-orbit of size $m$ containing $c'$ such cycles. Write $j$ for the number of points moved by $z$ there.

| $m$ | $c'$ | $j$ | $r$ |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 |
| 3 | 1 | 0 | 1 |
| 4 | 1 | 0 | 2 |
| 6 | 2 | 0 | 3 |
| 8 | 2 | 8 | 5 |
| 12 | 4 | 0 | 7 |
| 24 | 8 | 24 | 15 |

This is an exhaustive finite step. The displayed permutations in the [earlier check](README.md) generate groups of orders six and 24, hence faithful copies of the two [vertex groups][graph]. Starting from the identity subgroup, [sheets.py](sheets.py) repeatedly adjoins every outside element and closes under multiplication. This reaches every subgroup since every finite generating list occurs along some path. It finds 15 subgroups of $B$, tests the corresponding coset actions, and merges equal rows. Every transitive $B$-set arises this way. The count for $A$ provides a separate check of $f_a-f_A=c$ on permutation modules.

If $z$ acts trivially, the action factors through the height map to the integers, with $t$ acting as a single cycle. Conversely that action has $r=0$ everywhere. Otherwise at least one orbit moves eight or more points under $z$. Summing $5j\le 8r\le 5m$ yields

$$
 5\le \operatorname{rank} H_2(X';\mathbb Z)\le 5d/8
$$

for every connected finite cover $X'$ outside the height family. The degree-eight example attains both bounds. A direct lift of all four face words yields boundary rank 27 on 32 columns, independently of the orbit formula. For comparison the eight-sheet height cover gives rank 32 on 32 columns.

Both estimates persist sharply in families. On $k$ disjoint copies of the eight sheets, follow $t$ by a cyclic shift of copies. This preserves conjugacy, makes the action transitive and gives rank $5k$. For every degree above eight, add fixed points to the original action. Put $h=(5\ 8)$ in zero-based numbering, replace $a$ by $hah^{-1}$ and reset $b=u^{-1}a$ using the new $a$. This works because $h$ commutes with $u$. Replace $t$ by $th\rho$, where $\rho$ cycles the list consisting of 5 followed by all indices from 9 onward. These are fixed by the new $a$, so conjugacy is preserved. The new $a$ connects 2 to 8 and the new $t$ connects 5 through any extra indices to 8. The sole nontrivial $B$-orbit still gives rank five. [Direct ranks](sheets.log) test samples from each family.

## Does the obstruction really persist when the rank is zero?

Yes. For the height cover let $T=[G,G]$ and $H=T\rtimes\langle t^d\rangle$. By the [group calculation][perfect], $T$ is perfect, contains the involution $a$, and equals the kernel of height. Thus $[H,H]=T$ and $H_{\rm ab}=\mathbb Z$. Together with the rank-zero result and freeness above, the cover has integral circle homology. It satisfies D(2) by restriction of the same cellular splitting. Any hypothetical two-dimensional model would be almost acyclic. By [Howie's conclusion][tower], the involution would belong to a finitely generated perfect subgroup of $H$, impossible since this would also be such a subgroup of $G$. This repeats the [formal obstruction][finish] on the subgroup with all necessary hypotheses checked.

Any finite presentation of $H$ with $n$ generators and fewer than $n$ relators would have exactly $n-1$ relators, since the image of the degree-two boundary has rank $n-1$. That boundary would be injective and the presentation complex almost acyclic, the same contradiction. This rules out positive deficiency for arbitrary presentations.

For sharpness let $F_d$ be the inverse image of $H$ in the original free group $F$. It is free of rank $4d+1$ by the index formula, and the kernel of $F_d\to H$ is still $R$.

* **Module minimum.** The [four module generators][module] and their conjugates by $t^i$ for $0\le i<d$ give $4d$ generators over $\mathbb ZH$. Conversely $R/[R,R]$ surjects onto the kernel of $(F_d)_{\rm ab}\to H_{\rm ab}$. This target has rank $4d$ and trivial conjugation action, so fewer generators cannot suffice.
* **Normal minimum.** The $d$ translates of all five words normally generate $R$ in $F_d$ by coset decomposition. Keep all translates of the first four, plus just $a^2$. Write $w_i=t^iwt^{-i}$. In the quotient by these retained words, $a_i^2=1$ implies $u_i^3=[a_i^2,b_i^2]=1$, hence $((u_iv_i)^3)^2=1$ by the [braid identities][braid]. The translated fourth word gives $a_{i+1}=(u_iv_i)^3$. Induction supplies every discarded square, without needing a wraparound step. Thus $4d+1$ suffice, and the deficiency bound forbids fewer.

This proves zero deficiency and a gap of one throughout the height family. For the other covers the almost-acyclic premise fails. We draw no conclusion about the existence of two-dimensional models for them. In particular, the eight-sheet example refutes a possible inference from relative acyclicity to absolute vanishing. The [actual theorem proof][finish] uses circle homology only downstairs.

## Reproduction and limits

Use Python 3.10 or newer with the standard library, Lean 4.34.1 and the pinned project's Mathlib on the Lean search path. Run in this directory with `SRC` set to a Git checkout of the pinned source.

```sh
python3 -I -B sheets.py
python3 -I -B local.py
python3 -I -B extract.py "$SRC" | lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true --stdin
```

[The extractor](extract.py) compares the braid file byte for byte with the pinned Git blob, replaces its umbrella import with narrower imports and appends [Orbit.lean](Orbit.lean). [Six Lean checks](Orbit.log) cover the square propagation, both derivation compatibility equations and combination of the enumerated orbit bounds. The direct rational ranks and subgroup enumeration are exact Python calculations. The cohomology argument, classification and subgroup deductions above are mathematical proofs using the cited source results. We did not formalize those whole arguments or rebuild the upstream development in this test. Coefficient minimality refers specifically to rational vector spaces.

[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/theorems.tex#L3-L15
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Statements.lean#L17-L35
[wall]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Topology.lean#L102-L119
[words]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Groups.lean#L31-L50
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/complex.tex#L5-L25
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/group.tex#L7-L37
[perfect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Group.lean#L35-L76
[tower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Statements.lean#L51-L60
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Theorems.lean#L17-L51
[module]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/RelationModule.lean#L22-L39
[braid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/RelationModule/Braids.lean#L42-L62
