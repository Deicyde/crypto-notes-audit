# Finding 62 · The exact limit on prescribing whole fibers

In Note 195 a position of the grid has one copy on each sheet. The set of all these copies is a **fiber**. The proof needs to assign arbitrary values on one fiber and extend them across the grid.

**In the paper's binary example, four fibers can be assigned independently. Five are impossible.** This holds at every congruence level from four onward, at the original degree 16. The same conclusion holds for the other characteristic-two settings at their original degrees.

## An explicit obstruction

Pick the four corners $(0,0),(1,0),(0,1),(1,1)$. Set every copy of each corner to zero. At any fifth position, set a single copy to one and all its other copies to zero. No solution extends these data.

The reason is that adding up the values at each position, in the construction field, always gives a function of the form
$$
a+bx+cy+dxy.
$$
Zero at the four corners forces all four coefficients to vanish. At the fifth position the required sum is one. For an arbitrary choice of five positions, the five sums cannot vary independently because the space of such functions has dimension four.

The converse requires more than counting coefficients. The [proof for 64 elements](Sum.md) shows that whenever the evaluation rows $(1,x,y,xy)$ are independent, **all individual sheet values** at those positions can be assigned, not just their sums. For example, every two-by-two rectangle works. Three positions on one row already fail.

## Which part of the original theorem is affected?

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L59-L67) requires just one fiber. Its claim survives. The new obstruction puts a sharp ceiling on strengthening that particular interpolation step. It does **not** cap the normalized solution dimension at four. A solution may sum to zero over every fiber.

| Question | Answer |
|---|---|
| [How low can the line degree go?](Fiber.md) | Over 64 elements the minimum for a single fiber is 7 at level three and 15 thereafter. Over 81 elements it is 8 and then 17. In the other odd-characteristic cases at levels four and above, two consecutive possibilities remain. |
| [What happens at nearby degrees?](Binary.md) | In characteristic two, at cap $2h-1+s$ with $0\le s\le h/4$, exactly $(s+1)^2$ fibers can be prescribed with a suitable choice of positions. Only $s=1$ is the original matrix. |
| [How large can the original limit be?](Limit.md) | The 64-element example satisfies $4\le L\le25575421/131072$, improving the earlier upper bound of $12489/64$. Its exact value remains unknown. |

## Reproduction

Run **bash check.sh** with Python 3.10 or later. The package uses only the standard library. After verifying the hashes, the script compares the complete outputs of five checks.

* [fiber.py](fiber.py) and [seventeen.py](seventeen.py) expand the obstruction polynomials, including the separate 81-element certificate.
* [sums.py](sums.py) and [binarymoments.py](binarymoments.py) check the identities bounding the degrees of fiber sums.
* [limit.py](limit.py) checks the transfer restrictions and eliminates the finite systems used in the bound for $L$.

The certificates use exact arithmetic. The general arguments are written mathematics. They do not claim a new Lean proof or an exact computation of the full level-four dimension.
