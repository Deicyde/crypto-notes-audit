# Note 146 · The last gate changes the exact cost of inner product

**Corollary 1.4 survives this check.** At depth two, writing the answer as a union of rectangles gives a misleading guide to the optimum. For two $n$-bit inputs, let $N=2^n$. Each party can compute arbitrary local bits.

| Form of the answer | Gates including the output |
|---|---:|
| OR of ANDs computing the ones, $n\ge2$ | Exactly $N$ |
| Either output convention, $n=4$ | Exactly 16 |
| AND of ORs, $n=6$ | At most **51**, compared with 64 for the union of ones |
| AND of ORs, all sufficiently large $n$ | At most $(2/3)N+O(N^{3/4})$ |

Here the output convention is the **effective** connective after pushing negations to the inputs. Negating the output of an OR changes the convention. Both constructions fit the [paper's gate and preprocessing budgets](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/tex/intro.tex#L45-L55), even with charged NOT gates. The [Lean model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Definitions.lean#L59-L67) gives each party $s$ bits, counts AND and OR gates, and [includes free signs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L103-L122). Neither model requires the union of the ones. The 51-gate result is a [Lean theorem about the original predicate](Native.lean). We have no matching lower bound at six bits.

The paper gives an **asymptotic lower bound** for each fixed depth. [The formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Statements.lean#L53-L68) puts the constant and starting length after the choice of depth. The [proof from rigidity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Communication.lean#L63-L79) allows either output convention, as does the [communication-class consequence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/LowerBounds/Communication.lean#L81-L97). These finite and asymptotic improvements to the upper construction do not conflict with either result. This extends the [earlier depth comparison](../../v1-audit/146/README.md#checks-on-both-ends-of-the-depth-range). It adds no defect number.

## The two rectangle problems

A rectangle is a product of a condition on Alice's input and one on Bob's. Any such rectangle costs one AND after local preprocessing. For the zero set, take the OR of the two **complemented local bits** instead. AND all those ORs. If there are $m$ rectangles, this uses $m$ bits on each side, padded to $m+1$, and $m+1$ gates. No NOT gate is needed.

For a lower bound, discard the zero row and zero column of the inner product matrix. For $n\ge2$ each remaining row and column contains both values. Up to complementing the entire answer, a depth-two circuit gives a union of outputs of bottom gates and direct local tests. Each signed bottom gate is a rectangle or the complement of a rectangle. Any nonempty complemented rectangle contains a full row or column, as does any nonempty direct local test. None can contribute to this union. Thus one of the two colors must be covered by at most $s-1$ ordinary monochromatic rectangles. A constant or a local output cannot solve the problem.

For a one rectangle let its row span have binary dimension $d$. Fixing a column confines all the rows to one affine half of the span. Differences of columns annihilate the span. The rectangle has at most $2^{d-1}2^{n-d}=N/2$ entries. There are $(N-1)N/2$ ones. So the effective OR needs $N-1$ bottom gates. Use one per nonzero $x$, with Alice testing equality and Bob testing its product with $y$. This attains the bound.

For a zero rectangle, enlarge the row set to its span $U$ and the column set to the annihilator of $U$, still omitting zero vectors. A nonempty such rectangle corresponds to a nonzero proper subspace $U$. Identifying a nonzero column with the hyperplane $H$ on which it vanishes, the rectangle covers exactly the incident pairs

$$
x\in U\subseteq H,\qquad x\ne0.
$$

Over the binary field each nonzero vector specifies one projective point. These incident point and hyperplane pairs are called flags.

## Why four bits still need 16 gates

In dimension four there are 15 points, 15 planes and 105 flags. A point covers seven flags, a plane covers seven and a line covers nine. Suppose $p$ points, $h$ planes and $l$ lines cover all flags. At each unselected point $x$, write $h_x,l_x$ for the selected planes and lines through it. The planes containing each of these lines form a triple. After the first triple, each additional triple adds at most two planes since two lines through a point lie in a common plane. Hence $7\le h_x+1+2l_x$, including when $l_x=0$.

Summing over unselected points and then interchanging points and planes gives

$$
90\le6p+6l+7h,\qquad 90\le6h+6l+7p.
$$

If $p+h+l\le14$ then $p,h\ge6$, leaving $l\le2$. The area bound $105\le7(p+h)+9l$ is then impossible. This proves a lower bound of 15 bottom gates in either orientation. The one construction above attains it.

## A checkable six-bit circuit

[Fifty.lean](Fifty.lean) lists 50 binary three-dimensional subspaces as row lists and stores a column mask for each. Its kernel checks show the union is exactly the zero set on all $64^2$ pairs, **including** zero inputs. [Packed.lean](Packed.lean) connects the six coordinate bits to the masks. [Circuit.lean](Circuit.lean) constructs a circuit in the [shared model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L16-L65), proves its gate types and two levels, and evaluates its output. It uses signed conjunctions for the bottom gates. The output conjunction is padded with two true inputs, and repeated wires into a bottom gate do not change its value. [Native.lean](Native.lean) proves equality with [the source's count modulo two](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000146-inner-product-depth-two-threshold/lean/ThresholdCircuits/Definitions.lean#L20-L24), and concludes

~~~lean
HasCircuitAfterPreprocessing (@innerProduct 6) 51 2
~~~

[An independent check](check.py) reconstructs the table geometrically. Split the six-dimensional space into a symplectic plane with basis $e,f$ and a four-dimensional space $W=\mathbb F_4^2$ with alternating form $\operatorname{Tr}(\det)$. A Lagrangian is a subspace of half the dimension on which the form vanishes. Of the 135 Lagrangians, 15 contain $e$. In $W$ the five field lines partition the nonzero vectors. Take the ten spaces through $e$ coming from the other ten isotropic planes of $W$. Also take the 40 Lagrangians avoiding $e$ whose intersection with $e^\perp$ projects to one of the five field lines. Finally use the ordinary dot-product annihilators as the column sets.

The corresponding 55-space collection before dropping five is the [type III construction described by Bart De Bruyn](https://backoffice.biblio.ugent.be/download/879060/879070#page=6), with its size in [Table 2](https://backoffice.biblio.ugent.be/download/879060/879070#page=32). The [enumeration](check.log) checks all 315 isotropic lines before and after deletion and all 2,080 zero entries of the ordinary matrix. No priority claim is intended.

## Extending the saving to every large dimension

Here is a coordinate proof of the recurrence. Covers now include the zero vectors. Write $q=2^m$, $W=\mathbb F_q^2$, and $B(w,w')=\operatorname{Tr}(w_1w'_2+w_2w'_1)$. This is a nondegenerate binary pairing. The trace polynomial $X+X^2+\cdots+X^{2^{m-1}}$ is nonzero and has degree less than $q$, so some element has trace one. For nonzero $w$ the determinant functional takes all field values. Consequently a change of column names converts the standard dot product to $B$. The same applies after adjoining one more symplectic plane.

Use vectors $x=(a_x,b_x,w_x)$ in the new space. Its pairing is

$$
B'(x,y)=a_x b_y+b_x a_y+B(w_x,w_y).
$$

For each $u\in\mathbb F_q$ use coordinates $F_i(w)=w_1+u w_2,\ G_i(w)=w_2$. Include the extra choice $F_i(w)=w_2,\ G_i(w)=w_1$. In each coordinate system $B$ has the same formula. For any $w,w'$ some $i$ has $F_i(w)=F_i(w')$, by solving for $u$ or using the extra choice. In particular some first coordinate vanishes on any specified $w$.

* For pairs with both $b$ bits zero, lift the old rectangles, requiring a zero $b$ bit on each side.
* For each $i$, $z\in\mathbb F_q$ and $c\in\mathbb F_2$, take the same condition on both sides of a rectangle. The condition on $x$ is

$$
F_i(w_x)=b_x z,\qquad a_x=\operatorname{Tr}(zG_i(w_x))+b_x c.
$$

Two members have pairing zero by cancellation. Conversely suppose $B'(x,y)=0$ and $b_y=1$. Choose $i$ with $F_i(w_x)=b_xF_i(w_y)$ using the two properties above. Put $z=F_i(w_y)$ and $c=a_y+\operatorname{Tr}(zG_i(w_y))$. The equation for $x$ now follows from orthogonality. Swap the inputs if necessary. [Spread.lean](Spread.lean) verifies this extension for arbitrary types satisfying the pairing and coordinate identities, including arbitrary prior rectangles.

Thus starting at $A_6=50$ we can use $A_{2m+2}=A_{2m}+2q(q+1)$ rectangles. For $d\ge3$,

$$
3 A_{2d}=2\cdot4^d+6\cdot2^d-26.
$$

For odd $n$, choose the largest even $k\le n/2$ and put $r=n-k$. Regard the vector space as $X\oplus\mathbb F_{2^r}$ with $X$ of dimension $k$. Fix a binary-linear injection $\phi:X\to\mathbb F_{2^r}$. The graphs of $x\mapsto a\phi(x)$ for the $2^r$ choices of $a$ partition all vectors with nonzero first component, after deleting their shared origin. The restriction of any column to such a graph is a linear functional on $X$. Therefore each graph needs at most $A_k$ rectangles, using local evaluation of this restriction on Bob's side. For the remaining $2^r$ rows use singleton rectangles for their zeros. This gives at most $2^r(A_k+1)+1$ gates once $k\ge6$, which yields the stated bound.

## Reproduction and limits

With Lean 4.34.1, Python 3 and absolute checkout paths, run

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build ThresholdCircuits.Definitions
lake env sh "$AUDIT/audit-dec27/bridge146/replay.sh" "$SOURCE"
~~~

The [runner](replay.sh) checks the pin, rebuilds the five files with warnings as errors and compares [29 dependency reports](expected.log) and [the independent enumeration](check.log). The six-bit upper bound uses the upstream definitions directly. The general extension and its arithmetic are checked conditionally in Lean. The finite-field instantiation, the odd-dimensional partition, the reduction of depth-two circuits to rectangles and the geometric inequalities at four bits are written arguments. No general optimality of the zero cover is asserted.
