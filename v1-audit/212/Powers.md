# Note 212 · Does the matrix argument lose fields of small characteristic?

**Theorem 1.1 survives.** The [matrix theorem][statements] assumes an infinite field in Lean and the complex numbers in the [paper][intro]. The scalar theorem covers every field. We tested the step between them in characteristic dividing a prescribed degree, where the field may have no primitive root of unity of that order. In fact the scalar result follows from the infinite-field matrix theorem even without the formal proof’s [replacement of forms][replace].

## Independent reduction

Let $F$ be any field. Work first over its algebraic closure. Write each nonzero form $f$ of prescribed degree $d\ge 1$ as a sum of monomials, putting the scalar coefficient into one of the $d$ linear factors of each monomial. For term $j$ make a cyclic shift $U_j$ on $d$ basis vectors, weighting its successive edges by those factors. One circuit gives $U_j^d=f_j I$, where $f_j$ denotes that term.

In characteristic $p>0$ write $d=hp^a$ with $p$ not dividing $h$. In characteristic zero use $h=d$ and omit the last powering step. Take a primitive $h$-th root $w$, possibly one. The diagonal matrix $D$ with entries $1,w,\ldots,w^{d-1}$ satisfies $DU_j=wU_jD$, including at the wraparound. On one tensor factor per term, put $U_j$ in position $j$, $D$ on all earlier positions and identities on all later ones. Call the result $B_j$. For $j<k$ we get $B_kB_j=wB_jB_k$.

Consequently $(\sum B_j)^h=\sum B_j^h$. For two summands the intermediate coefficients in the binomial expansion are the Gaussian binomial coefficients evaluated at $w$. Their numerators contain $1-w^h$ and their denominators only $1-w^i$ with $0<i<h$. The relation also holds between any last summand and the sum of its predecessors, giving induction. For $h=1$ the identity is immediate. The $h$-th powers commute, so in positive characteristic the remaining $p^a$ power distributes over the sum. Thus $Y=\sum B_j$ has $Y^d=fI$. Use a one-by-one zero matrix for a zero form. For an empty family use size one.

Now place the different forms’ roots on separate tensor factors. They commute. After taking the prescribed powers the matrix quotient is exactly $r$ copies of the scalar quotient, so dividing by the positive size $r$ recovers every coefficient. The [formal matrix infimum][inf] bounds this tuple from below. Extending the scalar field preserves the rank of the finite matrix of monomial multiples in every degree. This proves the transfer. It assumes the matrix theorem, including its lower bound, and does not check its entire induction.

One can even return a tuple to $F$. The finitely many algebraic coefficients lie in some finite extension of degree $b$. Replace every coefficient by its $b$-by-$b$ multiplication matrix over $F$. This preserves the products and commutations. Each quotient dimension and the matrix size are multiplied by $b$, preserving their ratio.

## Check at a positive predicted coefficient

Over $\mathbb F_2$ use $x^6+y^6$, $x^2y^2$ and $x^4y$. In degree six the prediction is $7-1-3-2=1$. The two monomial forms together remove four different monomials because they share $x^4y^2$. The sextic removes one more dimension, leaving **two**. Ordinary repeated differentiation would annihilate all three operators in characteristic two, leaving seven. Lean instead uses [shifts of coefficient indices][shift], which transpose multiplication without factorials. Its [joint kernel][dual] has the required dimension.

The [exact check](powers.py) uses $w^2+w+1=0$ and two six-cycles for the sextic. The other forms use cycles of lengths four and five. Returning to the base field gives size $2\cdot6^2\cdot4\cdot5=1440$. We checked all commutations and power identities as polynomial matrices and computed ranks separately in degrees zero through nine. At degree six the matrix quotient has dimension $2880$, giving $2880/1440=2$. See the [log](powers.log).

The [actual proof][main] uses the algebraic closure of the original field and the direct comparison with ordinary forms. Its invocation of an infinite field preserves characteristic. We reviewed those links in the source and did not rebuild Lean.

~~~sh
python3 -B powers.py | diff -u powers.log -
~~~

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L34-L43
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Statements.lean#L14-L28
[replace]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Duality.lean#L143-L153
[inf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Duality.lean#L123-L131
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Duality/Contraction.lean#L39-L51
[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Duality/Contraction.lean#L127-L142
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/MainTheorems.lean#L18-L43
