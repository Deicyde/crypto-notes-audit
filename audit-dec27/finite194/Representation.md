# Sharp finite coefficients for the modified attaching map

For every odd prime $p=2m+1$, the additive group $M=\mathbb F_p^3$ admits a left action of [the exact group $G$ from Note 194][group] with

$$
|M|=p^3,\qquad M/\big(1+m(1-a)\big)M \cong (\mathbb F_p^2,+).
$$

This attains both [lower bounds](Lower.md) at once. The cokernel here is an additive quotient. The operator need not commute with the whole group action.

The point of comparison is the [all-coefficients clause][d2] in [Theorem 1.1][main]. For the test attachment $(1+m(1-a))\sigma$, evaluating a cellular two-cochain on $\sigma$ gives an arbitrary vector of $M$. The values of its coboundary on the lifted three-cell are exactly the image of the operator above. Hence the displayed quotient is the third cohomology group, as explained in [the cellular calculation](Lower.md#the-exact-cokernel). For [the paper's actual attachment][cycle] the operator is the identity, so this test confirms the importance of the coefficient and supplies no counterexample to the theorem.

## Finding the two field elements

Write $P=x^2+xy+y^2+x+1$. We need $P=0$. In characteristic three take $x=y=-1$. In every other odd prime characteristic the maps

$$
s\longmapsto s^2,\qquad y\longmapsto -3y^2+2y-3
$$

each have fibers of size at most two. Two inputs in the same fiber are equal or sum to $0$ and $2/3$, respectively. Both images have size at least $(p+1)/2$, so they intersect. Take $s,y$ at an intersection and put $x=(s-y-1)/2$. Then

$$
4P=(2x+y+1)^2+3y^2-2y+3=0.
$$

[Lean checks this argument](Representation.lean#L62-L117) by counting finite fibers. Any such pair works. There is no field extension or assumption that the order-three operators diagonalize.

## Checking all the relations

Act on column vectors $(X,Y,Z)$ from the left, with the rightmost map applied first. Use the following [linear automorphisms](Representation.lean#L119-L191).

$$
\begin{aligned}
a(X,Y,Z)&=(Y,X,-Z),\\
b(X,Y,Z)&=(X-Y,-Y,-Z),\\
u(X,Y,Z)&=(-Y,X-Y,Z),\\
v(X,Y,Z)&=(xX+yY,(x+y)X-(1+x)Y,Z),\\
t(X,Y,Z)&=(X-Y,Z,X+Y).
\end{aligned}
$$

The first three maps have evident inverses since $a^2=b^2=u^3=1$. The two-dimensional block of $v$ has determinant $1-P=1$, and $t$ has inverse $(X,Y,Z)\mapsto((X+Z)/2,(Z-X)/2,Y)$.

Direct multiplication gives $aba=bab$ and $a=ub$. In the first two coordinates the block of $uvu-vuv$ is $P\left(\begin{smallmatrix}1&-1\\1&0\end{smallmatrix}\right)$. The block $W$ of $uv$ satisfies $W^2-W+I=PI$, hence $W^3=-I$. The third coordinate is fixed by $u,v$. Therefore $(uv)^3=\operatorname{diag}(-1,-1,1)$ and $ta=(uv)^3t$. This verifies the conjugacy relation joining the two parts of the [paper's presentation][structure].

Lean proves the [equations](Representation.lean#L193-L252), checks **each original relator** under the free group lift, and [descends to the quotient](Representation.lean#L254-L290). In particular [`detect`](Representation.lean#L292-L312) gives an actual homomorphism $G\to\mathrm{GL}(M)$, with $a\ne 1$ in the image and $a(0,0,1)=-(0,0,1)$. Since $a^2=1$ in $G$, this also independently certifies the order-two fact used in [the obstruction argument][order]. This construction needs no assertion that the representation is faithful.

## Why the cokernel has exactly two coordinates

The map $D(X,Y,Z)=(X-Y,Z)$ is onto. For $C=1+m(1-a)$ we have $DC=(1+2m)D=0$. Every vector in $\ker D$ has the form $(X,X,0)$ and is fixed by $a$, so $C$ fixes it too. Thus $\operatorname{im}C=\ker D$. The additive first isomorphism theorem gives the displayed quotient, with $(0,0,1)$ representing a nonzero class. [`range_eq` and `exact_cost`](Representation.lean#L314-L375) check the range, nonsurjectivity and exact cardinality. The comparison with cellular cohomology is a written argument. The Lean file checks the coefficient algebra directly on the quotient presentation.

## Replay

Use Lean 4.34.1 and `LEAN_PATH` from the [pinned Mathlib environment][pin]. Set `SOURCE` to the root of the pinned checkout. From this directory the following commands compare the declaration excerpt byte for byte, reject placeholders and warnings, and compare all six reports with [Representation.log](Representation.log).

```sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
groups="$SOURCE/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Groups.lean"
sed -n '11,50p' "$groups" >"$out/group"
sed -n '15,54p' Representation.lean | cmp "$out/group" -
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' Representation.lean; then exit 1; fi
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true -Dpp.fullNames=true -DmaxHeartbeats=950000 --tstack=65536 \
  -R . Representation.lean >"$out/check" 2>&1
if grep -E 'warning:|error:|sorryAx' "$out/check"; then exit 1; fi
diff -u Representation.log "$out/check"
```

[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Groups.lean#L11-L50
[d2]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Definitions/Topology.lean#L106-L119
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Statements.lean#L17-L22
[cycle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/complex.tex#L7-L23
[structure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/tex/group.tex#L13-L36
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000194-wall-d2-counterexample/lean/RelationGap/Theorems.lean#L17-L25
[pin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lake-manifest.json#L4-L12
