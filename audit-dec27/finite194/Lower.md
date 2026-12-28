# How large must a finite local system be to detect the modified attachment?

Take an odd prime $p=2A+1$. Change the [attaching cycle][cycle] from $\sigma$ to $T\sigma$, where $T=(1+A)-Aa$ and $a$ is the [first generator][group]. Denote the modified complex by $X_T$. For any finite abelian group $M$ with a left $G$-action by automorphisms,

$$
H^3(X_T;M)\ne 0
\quad\Longleftrightarrow\quad
a\text{ acts nontrivially on }M/pM.
$$

Whenever this happens, **$|M|\ge p^3$ and $|H^3(X_T;M)|\ge p^2$**. These bounds also cover $p=3$ and groups with elements of order $p^2$ or with several different primary components. Equality in the first bound forces equality in the second.

This tests the [all-modules condition][d2] used in [Theorem 1.1][thm]. The paper attaches $\sigma$ itself. Its [proof][proof] gives vanishing for every module, and these lower bounds concern only the changed attachment.

## The exact cokernel

The same Hurewicz argument as in the paper realizes the new cycle. The group remains $G$ because the change is in dimension three. Use the paper’s lifted cellular bases, with $\sigma$ as the fifth basis vector in degree two and $\tau$ the only basis vector in degree three. Now $\partial\tau=T\sigma$. An equivariant degree-two cochain can take any value $m$ on $\sigma$, so its coboundary takes value $Tm$ on $\tau$. There are no higher cells. Thus

$$
H^3(X_T;M)\cong M/TM
$$

as additive groups. Here $TM$ denotes only the additive image. The coefficient $T$ has augmentation one, and $T((1+A)+Aa)=p$. The ordinary cellular boundary stays the same, and the lifted degree-three boundary remains injective because $\mathbb ZG$ is torsion-free as an abelian group.

Let $q:M\to V=M/pM$. By $a^2=1$ we have $(1-a)T=p(1-a)$ and $pM\subseteq TM$. If $(1-a)x\in pM$ then $Tx=x+A(1-a)x$ implies $x\in TM$. The converse follows from the first identity. This [image computation](Lower.lean#L24-L54) holds without finiteness. Thus $TM=q^{-1}(V^+_a)$, where $V^+_a$ is the fixed space. Since $p$ is odd, $V/V^+_a$ identifies with the negative eigenspace $V^-_a$ via $(1-a)/2$. In particular the cokernel is nonzero exactly when $a$ moves a vector of $V$.

## Why three independent coordinates are necessary

Write $z=(uv)^3=tat^{-1}$. The [five equations][group] imply $b^2=1$, $u^3=v^3=1$, $z^2=1$, and $z$ commutes with both $u$ and $v$. Indeed, $ab$ conjugates $a$ to $b$, so $u=ab$ and $(ab)^3=(aba)(bab)=(bab)^2=1$. Similarly $uv$ conjugates $u$ to $v$. The element $uvu=vuv$ interchanges $u$ and $v$ by conjugation, and its square is $z$. [Lean derives these facts](Lower.lean#L56-L103) directly from the equations.

Suppose $a$ moves some vector. Then $z$ does too, so $w=zv_0-v_0\ne0$ for a suitable $v_0$, and $zw=-w$. At least one of $uw,vw$ lies outside the line through $w$. Otherwise $u,v$ act on that line by scalars $r,s$ with $r^3=s^3=1$, making $z$ act by $(rs)^3=1$, impossible. Both candidate vectors still have negative sign under $z$. This gives [two independent negative vectors](Lower.lean#L164-L204).

There is also a [nonzero positive vector](Lower.lean#L105-L144). Otherwise $zy+y=0$ for every $y$ since $zy+y$ is fixed. Then $z$, its conjugate $a$ and the conjugate $b$ of $a$ all act by $-1$. Hence $u=ab$ acts trivially, so does its conjugate $v$, and so does $z$, a contradiction. This proof uses only the involution for the sign decomposition. It makes no assumption of diagonalizability for the order-three operators.

The two negative and one positive vectors give [an injection](Lower.lean#L206-L244) $\mathbb F_p^3\hookrightarrow V$. The negative plane transfers by $t^{-1}$ to $V^-_a$. Thus $|M|\ge |V|\ge p^3$ and $|M/TM|\ge p^2$. When $|M|=p^3$ the quotient $V$ has exactly three dimensions, and the two signs have dimensions two and one respectively.

## Check and limits

[Lower.lean](Lower.lean#L248-L322) constructs the quotient action and proves both cardinal bounds in `WallAudit.Lower.finite_lower`. For the second bound it takes representatives of the transferred negative plane in $M$ and proves that distinct representatives from different vectors give distinct classes modulo $TM$. The argument uses the five relator equalities in [source order](Lower.lean#L14-L19) for any acting group. [Join.lean](Join.lean) instantiates these hypotheses on the presentation and proves joint attainment of the two minima. The topology, comparison with singular cohomology and implication from equality in the first bound to equality in the second are written arguments.

With `LEAN_PATH` pointing to the [pinned Mathlib environment][pin], run

```sh
lean +leanprover/lean4:v4.34.1 -j1 -R . -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true -DwarningAsError=true Lower.lean | diff -u Lower.log -
```

The [log](Lower.log) contains ten axiom reports.

[cycle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/complex.tex#L7-L23
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Groups.lean#L31-L50
[d2]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Topology.lean#L102-L119
[thm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Statements.lean#L17-L23
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/theorems.tex#L7-L11
[pin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lake-manifest.json#L4-L12
