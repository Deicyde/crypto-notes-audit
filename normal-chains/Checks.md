# A finite test of the two-generator substitution

The [transfer proof](Two.md) solves two problems. It realizes the designated finite quotient on the embedded group at each level, and it makes the intersection of the ambient kernels trivial. The second property needs a separation argument. The checks here illustrate the first property.

## A tempting embedding that fails

Let $F=\langle x,t\rangle$ and put $x_i=t^ixt^{-i}$. The subgroup on $x_0,x_1$ is free of rank two. Give it the cyclic quotient of order two in which $x_0$ maps to the identity and $x_1$ to the nonidentity. The kernel cannot be the intersection with a normal subgroup of $F$. Killing $x_0$ in $F$ also kills its conjugate $x_1$.

This changes an actual matrix calculation. Take the one-entry matrix $1-x_0$. Its normalized nullity on that two-element quotient is one. If both generators have nonidentity images of order two instead, it is one half, since a solution must be constant on the two-element orbits of $x_0$. For the much larger change of index that can occur on replacing a subgroup by its normal core, see [the original 4,096-sheet example](Normal.md).

## Explicit noncommuting images

For $p=2,3,5$ take the group of triples $(a,b,c)$ over $\mathbb F_p$ with product
$$
(a,b,c)(d,e,f)=(a+d,b+e,c+f+ae).
$$
Its order is $p^3$. Use $(1,0,0)$ and $(0,1,0)$ as generators. They have order $p$, and their commutator is $(0,0,1)$.

In the group of functions on $\mathbb Z/p$ with values in a group $G$, extend by a shift $s$ acting by $f(i)\mapsto f(i+1)$. For each $g$ of order dividing $p$, set $v_g(i)=g^{-i}$. Then $[v_g,s]$ is the constant function with value $g$. This realizes the first commutator embedding. The shift and both functions have order dividing $p$, so repeat the same construction one level further. Finally, store the four resulting letters in a single block followed by blanks and apply the cyclic shift in Section 5 of [the proof](Two.md).

The [checker](transfer.py) evaluates the nested commutators in these actual finite groups, verifies all right-generator transitions in the recovered subgroup and checks that all other coordinates are trivial. It also checks the smaller quotient maps on that subgroup. These examples do not claim that the finite ambient images themselves form a residual chain.

On one, two and three distinct left cosets, it forms the matrix
$$
(f_1,f_2)\longmapsto
f_1(g)-f_1(gh_1)+f_2(g)-f_2(gh_2).
$$
The columns span all functions of sum zero on each coset. Indeed the generators connect the coset, and differences along a path give differences between arbitrary endpoints. Thus the kernel on each coset has dimension $p^3+1$. Direct elimination gives the same normalized nullity on all three selections. This tests the right action and the division by the sheet count used in the [Lean definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L19-L32).

Run **python3 -B transfer.py** and compare [the log](transfer.log).
