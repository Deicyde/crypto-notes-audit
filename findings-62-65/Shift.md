# Finding 62 · The two shifts cannot share one polynomial

**The most direct reading of the summary is impossible on every level m ≥ 3.** Even allowing a replacement for the finite product, no single polynomial matrix with constant term I can satisfy both translations modulo the respective powers named in the [README](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/README.md#L49-L52). A wrong substitution can produce a function of degree 63 on a line where the allowed degree is 16. The Lean proof uses two different polynomials in the correct order. The main counterexample survives.

Three independent calculations on the first noncommuting level give **12,489 independent solutions** in the 64-sheet example. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L16-L27) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L171-L178) guarantee at least 6,400. This gives a tighter upper bound on the congruence-chain limit for the original matrix over the field of 64 elements.

## The obstruction at four points

Use the [paper’s notation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L17). The coefficient matrices are U = u₁(1) = I + z E₁₂ and V = u₂(1) = I + z E₂₁, working modulo zᵐ. Here Eᵢⱼ denotes an ordinary matrix unit. Set P = qᵏ. Suppose a polynomial matrix A with A(0,0) = I satisfies

> A(x+1,y) ≡ U A(x,y) modulo xᴾ, and A(x,y+1) ≡ V A(x,y) modulo yᴾ.

Set x = 0 in the first identity and y = 0 in the second. The two paths from (0,0) to (1,1) force A(1,1) = UV = VU. But UV has upper-left entry 1+z² and VU has upper-left entry 1. **The contradiction starts at m = 3**, even in characteristic two. At m = 2 the two matrices commute and u₁(x)u₂(y) works. This last polynomial agrees with the finite product after reduction in both variables together.

The [infinite product in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L67-L101) lives in different rings for the two operations. Substituting x = 1 first yields U u₂(y), which at y = 1 gives UV. Substituting y = 1 first yields V u₁(x), giving VU. These are different iterated evaluations. Each coordinate substitution is valid in the ring used for it. There is no common evaluation at (1,1) compatible with both. Every uncorrected finite product instead evaluates to I there.

## A wrong step can break the degree test

Take p = 2, h = 8, q = 64, d = 16, m = 3 and P = 64². Write A, B for the coefficients of z in the upper-right and lower-left entries, and w for the coefficient of z² in the upper-left entry. Apply the [paper’s extension procedure](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L104-L115) with

> φ = w + A⁶³ + B⁶³.

These are polynomials in the matrix entries after [writing multiplication modulo z³ in a basis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L19-L31). The degree bound is D = 63 and Dh = 504 < P. On the 64 points over the origin φ is the nonconstant coordinate w. This is an allowed choice of interpolating polynomial. The formal proof leaves the selection of the polynomial existential.

Consider a row through the identity and put y = 0. Along this axis the [finite product](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L69-L79) is u₁(x−xᴾ). The prescribed operation first forms u₁(t)Wₖ, then discards powers of x at least P and evaluates at x = −t. After truncation the polynomial is (t⁸+x⁸)⁶³, so the result is zero for every t.

If one replaces u₁(t)Wₖ by Wₖ(x+t,0) before truncating, the product is unchanged because tᴾ = t. The truncated polynomial is x⁵⁰⁴. The resulting function t⁵⁰⁴ equals t⁶³ on this field. It disagrees with the correct answer at **63 of 64** inputs. Its unique polynomial of degree below 64 has degree 63. The column through the identity gives the same failure with exponent 1 in place of 8. The invalid shortcut loses the degree bound on both lines.

## What the checked proof does

Write R = u₁(xᴾ)Wₖ and C = u₂(yᴾ)Wₖ. The [telescoping identities](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L99-L133) and [two direction-specific statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L167-L191) give the following.

| Direction | Replacement | Agreement with Wₖ | Exact shift |
|---|---|---|---|
| Row | R | Modulo xᴾ | R(x+t,y) = u₁(t)R(x,y) |
| Column | C | Modulo yᴾ | C(x,y+t) = u₂(t)C(x,y) |

For each already fixed group element g u₁(t), [replacing Wₖ by R preserves the truncated value](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L29-L43). Only then is the exact translation of R used. The [extension proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Extension.lean#L59-L98) treats columns separately after exchanging variables. The [degree calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L54-L81) now applies. This is the step that produces a [solution for every prescribed function](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L50-L85), and hence [normalized nullity at least one at every level](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L31-L46).

### One finite polynomial does work with the other variable truncated

There is a useful stronger formulation for these parameters. Let k ≥ 1 and let T be C with all x powers at least P removed. Then **T has the exact column shift, the row shift modulo yᴾ, both monomial bounds and the same doubly truncated value as Wₖ**.

The column shift commutes with truncation in x. The [row factors](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L83-L95) give degₓ R ≤ h + 2h(1+q+⋯+q^(k−1)) < P. For the last inequality, start from h and add 2h qⁱ at step i. The next bound is at most 3h qⁱ < q^(i+1), since h > 2p ≥ 4 and q = h². Thus reducing T modulo yᴾ gives exactly R modulo yᴾ. This proves the row shift in that modulus. The column monomial bound is inherited from C by deletion. The row bound i ≤ h + d j follows from R for j < P and from i < P otherwise. This works because translating x preserves divisibility by yᴾ. It does not preserve divisibility by xᴾ.

## Exact rank at the first noncommuting level

At m = 3, the [coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L66-L115) range freely over all 64³ triples (x,y,w). A row varies x with y,w fixed. A column varies y with x and c = w−x⁸y fixed. Every function has a unique polynomial of degree below 64 in each variable, by interpolation. The table gives exact dimensions over the field of 64 elements. The restriction column counts independent values above (0,0).

| Degree limit on both lines | Dimension of solutions | Rank of restriction |
|---:|---:|---:|
| 6 | 784 | 49 |
| 7 | 1,297 | 64 |
| 16 | 12,489 | 64 |

By inclusion, **7 is the smallest degree** allowing arbitrary values on all 64 points over the origin on this cover. This calculation concerns m = 3. The theorem needs all m, so it does not justify lowering 16 throughout the tower.

**First calculation.** Impose the row condition by taking monomials xᵃyᵇwᶜ with a ≤ 16 and b,c < 64. This gives 69,632 unknown coefficients. Substitute w = z + x⁸y, where z here denotes a free column coordinate. The term with index i contributes to exponents (a+8i, b+i, c−i) with coefficient C(c,i) modulo 2. Reduce powers using X⁶⁴ = X, so a positive multiple of 63 reduces to 63. Force all coefficients of reduced y degree above 16 to vanish. The pair (a+8c, b+c) modulo 63 is preserved, giving 3,969 independent blocks. [Binary elimination](surface.py) gives rank 57,143. Appending the rows that read the coefficients at x = y = 0 raises rank by 64. The difference is the rank of restriction on the original kernel.

**Second calculation.** [Sparse elimination](intersection.py) intersects the spaces of row polynomials and column polynomials. It expands (w+x⁸y)ᶜ via the binary digits of c, uses no weight blocks and keeps track of the values at the origin on each dependence. The joint map on 139,264 coefficients has rank 126,775, again leaving dimension 12,489. Both calculations have only zero and one as matrix entries. Their ranks are unchanged under extension from the two-element field to the field of 64 elements.

**Third calculation.** The [axis check](axes.py) starts where x and y are both nonzero, then tests whether the missing lines can be filled in. Write z = w/(x⁸y). Each function there is uniquely a sum of terms

> xᵃ yᵇ G(z), with 0 ≤ a,b < 63 and deg G ≤ 63.

Indeed x,y range over the nonzero field elements and z ranges over the whole field. For the columns use z+1 = (w−x⁸y)/(x⁸y) and H(z) = G(z+1). In characteristic two this reverses itself. For the coefficient of index i put r = (a−8i) mod 63 and s = (b−i) mod 63 in the range 0 through 62. The tests for degree d < 63 are as follows.

1. **Away from the axes.** The row term is Gᵢ xʳ yˢ wⁱ, and the column term is Hᵢ xʳ yˢ cⁱ. Set Gᵢ to zero if r > d and Hᵢ to zero if s > d. Different triples (a,b,i) give different monomials in each expansion, so these tests act separately.
2. **At the axes.** The 63 known points determine the missing value of every line because d < 63. At x = 0 only terms with r = 0 survive from the rows. Their y degree must be at most d for the column at x = 0, where c = w. Hence Gᵢ must also vanish if r = 0 and s > d. At y = 0 the column expansion likewise forces Hᵢ = 0 if s = 0 and r > d.
3. **At the origin.** Where r = s = 0 the two extensions must give the same value for each w. Thus Gᵢ = Hᵢ there. The two indices 0 and 63 remain distinct since w can be zero.

These conditions are sufficient too. Extending each interior line by its polynomial gives the two axes, the second test makes those lines valid, and the third ensures consistency where they meet. The only coefficient transformation required is Hⱼ = ∑ᵢ C(i,j) Gᵢ modulo two. At d = 16 the 3,969 systems have dimensions 1 through 7 with respective multiplicities 257, 899, 1,145, 1,380, 252, 33 and 3. Their weighted sum is **12,489**. Further requiring the shared origin values to vanish lowers the sum by 64, confirming the restriction rank.

**Direct lower bound.** The [published family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L109-L126) also gives a larger elementary count if each term uses its own remaining degree. Put v = w⁸−xy⁸. Use wⁱvʲxᵃyᵇ with 0 ≤ i,j ≤ 7, a ≤ 16−j and b ≤ 16−i. These have the required line degrees. At fixed x,y their leading w degrees i+8j run through 0 to 63. In a linear relation, descending through these degrees forces each polynomial in x,y to vanish on the whole grid, hence to vanish identically by interpolation. The count is (17+16+⋯+10)² = 11,664.

## Which limits does this bound?

**Original matrix over the field of 64 elements.** There are 64³ points in G/N₃ and **64 sheets** indexed by H/N₃. The [group-algebra matrix](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L99-L102) is over H, so [normalization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L32-L49) divides by [H : N₃] = 64. Hence ν(N₃) = 12,489/64 = 195.140625. For the [congruence chain starting at N₂](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L31-L46), every subsequent Nₘ with m ≥ 3 lies inside N₃ and has power-of-two index in H. The [first explicit limit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L114-L123) therefore satisfies

> **1 ≤ L ≤ 195.140625**.

This improves the upper bound of 289 from the [initial grid](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L130-L136). The upper bound uses [monotonicity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Monotone.lean#L57-L77) and also applies to any residual chain in H of power-of-two indices eventually contained in N₃. This includes the two intersection constructions. The lower bound of one uses extension on the congruence chain. In fact [one intersection chain has limit zero](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L68-L83). The calculation does not identify L or give the same interval for arbitrary residual chains.

**Matrix transported to a target field.** The [proof of the general theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L19-L22) uses [the degree-six field at p = 2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L84-L91). It [writes the original matrix in prime-field coordinates before extending scalars](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L112-L142). The first operation [multiplies nullities by six](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Scalars.lean#L79-L84). The [field extension and group identification](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Scalars.lean#L28-L33) preserve the resulting nullities and the corresponding subgroup indices. Thus the corresponding congruence chain for that larger matrix has

> **6 ≤ L′ = 6L ≤ 1170.84375**.

The distinction still matters when the target field itself has 64 elements. The matrix built by this route has already undergone the sixfold expansion.

## Reproduction and scope

Run the following in this directory with Python 3.11 or later and Lean 4.34.1.

```sh
python3 -B shifts.py
python3 -B surface.py
python3 -B intersection.py
python3 -B axes.py
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false ShiftCheck.lean
```

[Shift calculations](shifts.log) · [Block ranks](surface.log) · [Intersection ranks](intersection.log) · [Axis calculation](axes.log) · [Lean output](ShiftCheck.log)

[shifts.py](shifts.py) checks the two directions modulo z³ at three cutoffs, the merged polynomial and all 64 inputs in each axis example. [ShiftCheck.lean](ShiftCheck.lean) proves the abstract four-corner obstruction, the bound on the row degree and selected arithmetic. The matrix interpretation, proof trace and rank derivations are written arguments. The exact ranks were computed independently in Python. This check did not rebuild the upstream Mathlib project.
