# Note 212 · Does the finite field have enough interpolation points?

**The ordered construction can require arbitrarily large extensions of the binary field. Theorem 1.3 survives.** On $k$ disjoint quadrics in $2k$ variables, a natural order of the [mixing steps][mix] needs at least $k+2$ field elements. This is sharp. The [paper][extend] and [Lean][final] both extend the field first. We also give a direct proof of [Proposition 7.2, Step 1][step] that works over the original field, even for matrices of any size.

## An independent proof of both dimension bounds

Write $R_n=F[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2)$ in characteristic two. Let $A$ be any [commuting tuple of square-zero matrices][tuple] of size $r$ with normalized cokernel series $H$. Adjoin $t=x_{n+1}$ and in every entry substitute

$$
x_i\longmapsto x_i+t .
$$

Every linear form has square zero, so the substitution fixing $t$ defines a graded automorphism of $R_{n+1}$. Applying it twice gives the identity. It preserves all the matrix relations and keeps the size $r$. Before the substitution the new cokernel is the old one tensored with $F[t]/(t^2)$. Thus the full normalized series is **exactly** $(1+z)H$.

Setting $t=0$ gives the old tuple. Setting $x_j=0$ instead sends the old $x_j$ to $t$ and the other $x_i$ to $x_i+t$. These form a basis of the remaining linear forms, so the induced ring map is an isomorphism. Taking the cokernel commutes with setting a variable to zero, since both operations just impose relations on the free module. Every [section][section] therefore has normalized series **exactly** $H$. This proves both bounds with equality for the same tuple.

## A sharp test of the interpolation argument

Take $n=2k$, $m=k$, $d=2$ with $k\ge1$, right at the [theorem's boundary][main]. Use size one with forms $x_1x_2,\ldots,x_{2k-1}x_{2k}$. Each pair contributes $1+2z$, so $H=(1+2z)^k$.

Write $B_j$ for these forms renamed in increasing order to skip variable $j$ among $2k+1$ variables. Start at $B_1$. At step $j=2,\ldots,2k+1$ replace the current tuple $C$ by the [pencil][pencil] $(1-s_j)C+s_j B_j$. Require that after step $j$, setting **any** of the first $j$ variables to zero leaves series at most $H$. This is the intermediate guarantee of the [induction][mix] in this order. No particular order is required by the theorem.

Over the binary field every step selects one of its inputs. Each $B_j$ misses the target on all $2k$ other sections. One quadratic disappears and leaves two free variables, giving

$$
(1+z)^2(1+2z)^{k-1}=H+z^2(1+2z)^{k-1}.
$$

In degree $k+1$ the excess is $2^{k-1}$. In degree two the excess is one, which already suffices to force the following threshold.

**Necessity.** No $s_j$ can be one, since $B_j$ fails the first section. Set $S_1=1$ and $S_j=S_{j-1}/(1-s_j)$, with $S_0=0$. The tuple at step $j$ is

$$
S_j^{-1}\sum_{i=1}^j (S_i-S_{i-1}) B_i .
$$

For pair $r$ put $a=2r-1$, $b=2r$, $c=2r+1$. At any step $j>b$, setting $x_c=0$ leaves only $(S_j-S_b)x_ax_b/S_j$ from this pair. If it vanishes then at most $k-1$ quadrics remain in degree two. The section exceeds $H$. Thus $S_j\ne S_b$ for every $j>b$ and every even $b$. In particular $S_2,S_4,\ldots,S_{2k},S_{2k+1}$ are pairwise distinct and nonzero. Including zero requires $k+2$ elements.

Also $S_b\ne S_a$, since at step $b$ the section killing $x_b$ leaves only $(S_b-S_a)x_ax_c/S_b$ from this pair.

**Sufficiency and count.** Take any nonzero $S_j$ satisfying these restrictions, with $S_1=1$. Use $s_j=1-S_{j-1}/S_j$. Up to the common divisor $S_j$, pair $r$ is

* $S_jx_bx_c$ for $j<b$,
* $S_a(x_b+(S_b/S_a-1)x_a)(x_c+((S_j-S_b)/S_a)x_a)$ for $j\ge b$.

The second identity follows by expanding and using $x_a^2=0$. These $2k$ linear factors are independent, each with its own leading variable from $x_2$ through $x_{2k+1}$. Modulo their span, $x_1$ generates the one-dimensional quotient of the space of linear forms. Each completed pair makes $x_b$ and $x_c$ nonzero multiples of $x_a$. At $j=b$ only $x_b$ is a nonzero multiple. Thus precisely $x_1,\ldots,x_j$ lie outside the span. Killing any of these leaves the factors a basis and gives $H$. Every later variable is itself a factor and gives the larger series above. The full series is $(1+z)H$ throughout. Each step therefore meets the comparisons with both inputs on every section.

For a field of order $q\ge k+2$, $S_{2r}$ must avoid zero, the $r-1$ earlier even values and the preceding odd value. These are distinct. Then $S_{2r+1}$ must avoid zero and the $r$ even values so far. Each choice has $q-r-1$ options. Hence the exact number of successful parameter sequences is

$$
\prod_{r=1}^k(q-r-1)^2.
$$

For example, set all odd values to one and choose distinct even values outside $\{0,1\}$.

## Impact and checks

The field restriction concerns this interpolation procedure. The construction in the first section avoids it. Elsewhere the proof still uses an infinite field, including for [mixing arbitrary tuples][final]. Extending the original scalar forms preserves every quotient dimension, since the finite matrices of their monomial multiples have the same ranks after extension. Lean needs only the [one-sided dimension comparison][compare] for the [induced map][map]. The lower bound over the extension therefore gives the required bound over the original field.

Run `python3 -I -B fields.py` and compare [fields.log](fields.log). The [script](fields.py) enumerates the choices passing the degree-two test over fields of orders two and four through $k=4$ and eight through $k=2$. Over the four-element field the counts are $4,4,0,0$. It also computes full quotient dimensions and every section in every degree for the explicit constructions in the log, by row reduction on square-free monomials. The threshold proof is a written argument.

[mix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/AddingVariable.lean#L114-L141
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/prelim.tex#L3
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo.lean#L86-L105
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/boolean.tex#L84-L91
[tuple]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/SquareZeroTuples.lean#L14-L17
[section]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/AddingVariable.lean#L99-L110
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L54-L59
[pencil]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Quadrics/Mixing.lean#L74-L76
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Background/ChangeOfRing.lean#L58-L61
[map]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Background/ChangeOfRing.lean#L82-L95
