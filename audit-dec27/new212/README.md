# Note 212 · Which dimensions can one tuple control?

**Theorem 1.1 passes this comparison.** For each fixed list of positive degrees, every actual homogeneous tuple over every field leaves at least the predicted dimension in **each** degree. The hypothesis allows zero forms. There is no genericity or independence test. The matrix argument used to prove this is stronger than a separate numerical bound in each degree, but it does not establish generic equality for ordinary forms.

## From the proof back to the scalar statement

* [The paper][paper] and [Lean][scalar] use the same field, number of variables and assigned degrees. The [order and truncation][order] test every coefficient and delete the first nonpositive one and everything after it. Real coefficients keep the counts independent of field characteristic. The empty list of forms is allowed. In zero variables all positive-degree forms vanish and both sides have just the constant term 1. A degree-zero **generator** is outside the assumptions, while degree zero of the **quotient** is included.
* The [quotient dimension][image] is the rank of the image of the [homogeneous piece][quotient] in the quotient by the whole ideal. The domain is finite-dimensional, so the image is finite-dimensional too. [The rank identity][rank] projects arbitrary ideal expressions to the requested degree and identifies this number with the monomial count minus the rank of the monomial multiples. Repeated generators and zero generators cause no loss of validity.
* In [the paper’s proof][paperproof] and [the Lean induction][induction], the auxiliary infimum equals the truncated series. In particular, [positivity at a later degree][earlier] would force positivity earlier. The [scalar comparison][comparison] applies to the given forms. The [final proof][proof] extends their coefficients to the algebraic closure of the original field, compares with the infimum there and [bounds the extended dimension by the original one][extension]. This direction suffices. The argument never needs one ordinary tuple to attain any minimum.

The quantifier worth testing is in **Theorem 1.2**. The [paper][matrixpaper] works over the complex numbers and [Lean][matrix] over every infinite field. Each fixes the exponents before taking a separate infimum in each degree. The [matrix quotient][matrixdef] is by the sum of the images of the powers, divided by the positive matrix size. Although Lean takes the field-linear span of all image vectors, each image is already closed under polynomial multiplication. Projecting the input vectors to degree $e-d_i$ gives the full relation space in degree $e$, with zero contribution if $e<d_i$.

## A single tuple for all degrees of a fixed list

Here is a written consequence of [the finite simultaneous theorem][finite]. Write $K_e$ for the **truncated** prediction and $H_e$ for the unnormalized matrix quotient dimensions. For fixed $n,m,d_1,\ldots,d_m$ and $\epsilon>0$, there is a threshold $R$ such that for **every** field and **every** size $r\ge R$, one commuting tuple of linear matrices satisfies

$$
0\le H_e/r-K_e\quad\text{for every }e,\qquad
\sum_{e\ge0}(H_e/r-K_e)<\epsilon.
$$

The tuple may depend on the field and the size. The threshold need not. The lower bound holds for every tuple by Theorem 1.2 over the algebraic closure, since the finite relation matrices preserve their ranks under field extension. For $m\le n$, take $Y_i=x_iI_r$. The surviving monomials give the entire series exactly. Zero variables were covered above.

**Cut off the tail.** Suppose $m>n>0$. Put $L=1+\sum_{i=1}^n(d_i-1)$ and choose a positive integer $q$ with $1/q<\epsilon$. Over an algebraic closure of the prime field, take the simultaneous witness through degree $L-1$ with error at most $1/(2qL)$ per coefficient. Write $X_i=x_iI$ for $i\le n$ and $X_i=0$ otherwise. Replace each matrix $Y_i$ by

$$
(1-t)Y_i+tX_i.
$$

They still commute since the added matrices are scalar. Every relation matrix depends polynomially on $t$. Keep one minor witnessing its rank at zero for each $e<L$. In degree $L$ also keep a full-row-rank minor at one, using the map **into** the degree-$L$ piece. Such a minor exists since any monomial of degree $L$ contains some $x_i^{d_i}$ with $i\le n$. One parameter avoids all these finitely many roots in the infinite closure. The earlier dimensions can only decrease and degree $L$ vanishes. Multiplication by the variables generates each next piece, so all later dimensions vanish too. The lower bound forces the same zero tail for $K$. The normalized total excess is at most $1/(2q)$.

**Return to arbitrary fields.** The finitely many coefficients lie in a finite extension of the prime field. Replace each coefficient by its multiplication matrix in a basis of that extension. This preserves commutation and powers, multiplying both the size and every quotient dimension by the extension degree. For the rational witness clear denominators by scaling the linear matrices. This preserves the images of the powers over the rationals and gives integral commuting matrices. Keep nonzero minors witnessing the resulting ranks through $L$. Reduction preserves these rank lower bounds outside the finitely many primes dividing those minors. For each exceptional prime repeat the closure and descent argument over its own prime field. Extension to any field of the same characteristic now preserves ranks. This gives a finite list of usable blocks with sizes bounded by some $B$.

**Fill any large size.** For the relevant block of size $b$, take $a$ copies and $t$ copies of the size-one tuple $X$ above, where $r=ab+t$ and $0\le t<b$. Quotient dimensions add under direct sums. Each extra copy has total dimension $C=\prod_{i=1}^n d_i$. Thus the total excess before division by $r$ is at most $ab/(2q)+tC$, which is below $r/q$ whenever $r>2qBC$.

## Why the list must be fixed

Over a finite field, even with two variables and just three matrices, **no fixed tuple of any size has total normalized excess below 1 for every positive exponent list**. This tests the order of the quantifiers. It does not contradict either theorem.

Write $M=F[x,y]^r$ and let $U,V,W$ be such a hypothetical triple. For $(1,1,D)$ the prediction is 1 in degree zero and zero thereafter. Below degree $D$ the quotient is that by $U,V$ alone. As $D$ grows, the bound on total error would force this pair quotient to vanish in all sufficiently large degrees, since each nonzero piece costs at least $1/r$. The same holds for $U,W$ by using $(1,D,1)$.

In fact $U,V$ then span degree one from constants. To see this put $N=M/UM$. The maps $V:N_{e-1}\to N_e$ are eventually onto, so the dimensions of $N_e$ are bounded. A zero determinant of $U$ would give a nonzero homogeneous polynomial kernel vector by clearing denominators and taking a homogeneous part. Its monomial multiples would force unbounded kernel dimensions, hence unbounded cokernel dimensions since $\dim M_e-\dim M_{e-1}=r$. Thus $U$ is injective and $\dim N_e=r$ in every degree. After extending scalars choose a linear form $l$ not dividing $\det U$. Multiplication by $l$ is injective on $N$, since reducing $lw=Uv$ modulo $l$ forces $v$ divisible by $l$. It is therefore an isomorphism between successive degrees and commutes with $V$. Surjectivity of $V$ in high degrees implies surjectivity onto $N_1$, which descends by rank. The same proof applies to $U,W$.

Let $u,v$ act by $U,V$. Degree-one generation and polynomial linearity imply by induction that $M_0$ generates $M$ over $F[u,v]$. The graded dimensions agree with a free module of rank $r$, so this presentation is an isomorphism. Commutation now expresses $W$ as $uA+vB$ with constant matrices. The degree-one spanning property of $U,W$ makes $B$ invertible.

Let $p$ be the characteristic and $s$ the finite order of $B$. Take $d=ps$. Modulo $u^2$, the $s$-th power of $uA+vB$ has the form $v^sI+uv^{s-1}C$. Raising this to the $p$-th power leaves only $v^dI$ modulo $u^2$, even if $A$ and $B$ do not commute. Thus for **$(2,d,d)$** the sole surviving monomial $uv^{d-1}$ modulo $u^2,v^d$ survives the third power relation too. Degree $d$ has normalized dimension 1. The series $(1-z^2)(1-z^d)^2/(1-z)^2$ has positive coefficients before $d$ and coefficient zero there, a contradiction.

A concrete instance over $\mathbb F_2$ uses $U=xI$, $V=yI$ and $W=xA+yB$ with

$$
A=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
B=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$

This tuple matches the prediction for $(2,2,2)$ but leaves two dimensions instead of zero in degree four for $(2,4,4)$. The ordinary forms $x^2,y^4,xy^3$ attain the latter prediction. Both cases obey the lower bound.

## What was checked

* [AllDegrees.lean](AllDegrees.lean) proves the zero-tail implication from generation and the lower bound, the finite sum estimate, additivity of excess and the arbitrary-size inequality with integer arithmetic.
* [Profile.lean](Profile.lean) proves the coefficient product rule and cancellation at $ps$ from the matrix multiplication laws, $B^s=I$ and characteristic $p$. It also verifies the first zero and the only possible surviving monomial.
* [check.py](check.py) computes ranks independently over the two-element field. It checks the displayed examples and all 256 choices of $A,B$ of size two with the first two matrices fixed. See [the numerical log](expected-python.log).

The source comparison, perturbation, descent, finite list of characteristics, and change of module coordinates are written arguments. The new Lean checks use Std and do not import or rebuild the upstream proof. Run `sh replay.sh` here with elan, Lean 4.34.1 and Python 3.10 or newer. The [runner](replay.sh) compares both outputs to the recorded logs, including [eleven axiom reports](expected.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L13-L30
[scalar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Statements.lean#L14-L19
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L20-L34
[quotient]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L42-L48
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Sanity.lean#L138-L167
[paperproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/induction.tex#L80-L82
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Induction.lean#L31-L65
[earlier]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Induction/Step.lean#L28-L32
[comparison]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Duality.lean#L143-L153
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/MainTheorems.lean#L35-L43
[extension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Background/ChangeOfRing.lean#L58-L73
[matrixpaper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L34-L45
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Statements.lean#L21-L28
[matrixdef]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L76-L93
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/MainTheorems.lean#L23-L33
[image]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L69-L74
