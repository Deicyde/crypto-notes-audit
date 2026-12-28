# Note 213 · How many subsets give the same answer?

[Theorem 1.1][paper] and [Theorem 5.1][erase] survive this check. Take any $2(q-1)$ bases of $(\mathbb Z/q)^n$, with $q$ a prime power and $n\ge1$. Write $d=(q-1)n$. For **each** target we get the following bounds, counting different sets of **positions**.

| Pool | Minimum guaranteed by the degree argument | When equality is possible |
|---|---:|---|
| All bases together | $2^d$ | Only $q=2$ |
| After deleting any one position | $2^{d-1}$ | Only $q=2$ or $(q,n)=(3,1)$ |

These are additional conclusions. Lean [asks only for existence][defs]. It [indexes the pool by basis and column][pool] and [proves the equivalence for existence][index]. There is no bijection with value multisets. In four copies of $1$ modulo three, the target $1$ has five indexed witnesses but only two submultisets, of sizes one and four. Removing one copy leaves two witnesses for $0$, the empty and full subsets. For $q=2$, an intact basis remains even after the deletion. Every choice off that basis has a unique completion.

## The count and the consequence of equality

Write $v_i$ for the $m$ surviving columns and $q=p^a$. The [upstream proof][proof] ensures that each target $t$ occurs. Its indicator on the Boolean cube is the coefficient of $X^t$ in

$$
\prod_{i=1}^m (1+x_i(X^{v_i}-1))
$$

over the group ring in characteristic $p$. By [Olson's lemma][olson] its multilinear degree $b$ is at most $d$. Fix a monomial of degree $b$ with nonzero coefficient. For each assignment of the other $m-b$ bits, the alternating sum of the indicator over the chosen bits is that same coefficient. Hence each assignment contributes at least one witness. This gives at least $2^{m-b}\ge2^{m-d}$.

Equality forces $b=d$ and **exactly one completion** per assignment of the $k=m-d$ free bits. Moreover every determined bit is affine in the free bits over $\mathbb F_p$. Indeed, set that bit to one and take the alternating sum over the other $d-1$ chosen bits. This has degree at most one and equals the original top coefficient times that bit of the unique completion. We use signs $(-1)^{\#\text{ zeros}}$ in both sums.

## Odd characteristic

An affine Boolean-valued function in odd characteristic is constant, a bit or its complement. Two nonzero coefficients would give at least three values by varying those inputs. Toggle the coordinates of one witness and negate the corresponding columns, turning the target into zero. The zero-sum sets are now precisely unions of $k$ disjoint blocks, each consisting of a free bit and the coordinates copying it. Any fixed positions must stay off. Each block has at least two members since every basis column is nonzero.

With $m=2k$ or $2k+1$, the blocks are pairs of opposite columns, with possibly one fixed position or one triple. Take one position from each pair. Their subset sums are all distinct, even allowing a fixed position if present. Indeed any collision gives a forbidden nonempty zero sum by using opposite partners for negative signs and ordering the difference to give the fixed position a positive sign if needed. Without a triple this gives $2^d>q^n$ distinct sums, impossible.

With a triple $u,v,w$, use the three partial sums $0,u,u+v$ as well. A nonzero difference between them is a nonempty proper subsum of the triple, using $u+v+w=0$ to reverse signs. The same collision argument gives $3\cdot 2^{d-2}$ distinct sums. This exceeds $q^n$ except when $q=3,n=1$, as claimed.

## Powers of two from four on

First, any two surviving bits can be assigned arbitrarily while keeping the same target. It suffices to check coverage after **three** deletions from the original pool, since one may subtract the sum of the prescribed ones. Here is a short verification independent of the [earlier general deletion argument](../../note-213/Mixed.md).

Apply the [three-part split][split] to the remaining positions. The first part covers a subgroup. In its quotient $K$, the other parts give two nonzero products. Suppose $K$ is nontrivial with $r$ cyclic factors and write $D=d(K)$ in the paper's notation. Each original basis contributes at least $r$ outsiders by reduction modulo two in $K$. The products thus have combined length at least $2r(q-1)-3$. If a cyclic factor has order below $q$, then $D\le r(q-1)-q/2$. One product has length at least $D$ and [covers all of the quotient][olson].

Otherwise $K=(\mathbb Z/q)^r$. Unless already done, the longer product has length $D-1$ and the shorter has at least $D-2$. If any shorter-side factor can extend the longer product without killing it, we are done. Otherwise all shorter-side vectors are [periods][period] of the longer product. If these generate $K$, its nonempty support is all of $K$. If they do not, they lie in an index-two subgroup $L$ isomorphic to $(\mathbb Z/q)^{r-1}\oplus\mathbb Z/(q/2)$ by a change of basis. Their product stays nonzero in the subgroup ring, so its length is at most $d(L)=D-q/2$. This forces $q=4$ and equality. They therefore cover $L$. An intact basis supplies a remaining position outside $L$ to reach the other coset. In each case the first part corrects the error in the original subgroup.

Now equality in the count would make the witnesses a translate of a binary linear space $C$ of dimension $k$. No two coordinates agree throughout $C$, by the two-bit property above. Write $a_i=v_i\bmod 2$, all nonzero. For any $x,y\in C$,

$$
\sum_i a_i x_i y_i=0.
$$

Indeed after toggling a fixed witness as before, each word has signed column sum zero modulo $q$. Subtract the sum for $x\oplus y$ from the sums for $x$ and $y$, divide by two, then reduce modulo two. For $q\ge8$ the same argument with three words gives $\sum_i a_i x_i y_i z_i=0$, by inclusion-exclusion with factor four.

Fix a subspace $W$ of $\mathbb F_2^n$, take $J=\{i:a_i\in W\}$ and let $s=|J|$. The subcode supported in $J$ has dimension at least $\lfloor s/2\rfloor$. To see this, send a basis of $\mathbb F_2^n/W$ to distinct indeterminates in a rational function field of characteristic two. This linear map on labels vanishes precisely on $W$. The displayed identity makes the projection of $C$ onto the other $m-s$ positions orthogonal to itself for a nonsingular diagonal form. Its rank is at most $\lfloor(m-s)/2\rfloor$, and extending scalars preserves rank. Subtract this rank from $k=\lfloor m/2\rfloor$.

Take $W$ spanned by one nonzero label. All labels are nonzero, so $J$ has at most $2(q-1)$ positions since each reduced basis is independent. The supported subcode is self-orthogonal for the ordinary dot product and thus has dimension exactly $\lfloor s/2\rfloor$. Every nonzero word in it has even weight at least four. By the two-word identity a word of weight two would force identical coordinates throughout $C$.

* For $q=4$ this rules out $2\le s\le6$. With $h=\lfloor s/2\rfloor$, the total weight of its words would require $4(2^h-1)\le s2^{h-1}$, false throughout.
* For $q\ge8$ choose a nonzero supported word $x$ of smallest weight if $s\ge2$. For any $y\in C$, the componentwise product $xy$ is even by the two-word identity and orthogonal to the supported subcode by the three-word identity. Thus $xy$ belongs to that subcode. For even $s$ the subcode equals its orthogonal complement in the block. For odd $s$ that complement adds only the all-ones direction, of odd weight. Minimality gives $xy=0$ or $x$, again forcing identical coordinates.

Hence all labels are distinct. Pick two and take their binary span. Its $J$ has two or three entries and must support a nonzero word. The only possible dependence is the sum of all three labels, so this word uses all three. The two-word identity then forces every word of $C$ to agree on those three positions. This final contradiction rules out equality.

## Replay and scope

Run **python3 -I -B fibers.py** and compare [the log](fibers.log). The [enumeration](fibers.py) checked 4,694 normalized pools and 24,015 deletion cases, comparing every target. In dimension two the exact minima before and after deletion are 24 and 10 modulo three, 144 and 72 modulo four. An invertible change sends the first basis to the standard one. Column signs only translate targets by toggling the chosen bits, including after a deletion when applied to survivors. The enumeration also drops order and redundant deletions of identical columns. The general proof above is by hand. No Lean rebuild is claimed here.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/intro.tex#L3-L17
[erase]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L3-L7
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Definitions.lean#L14-L24
[pool]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Background/Families.lean#L30-L35
[index]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Background/Families.lean#L64-L73
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L131-L157
[olson]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/Olson.lean#L145-L160
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L49-L56
[period]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L75-L98
