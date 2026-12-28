# Note 212 · How large must the matrices be in the five-cubes example?

**Size two is the exact minimum over the complex numbers.** In the [example following Theorem 1.2][paper], five cubes of scalar linear forms in three variables always miss at least one quartic dimension. A single pairwise commuting tuple of five $2\times2$ linear matrices attains the predicted zero in degree four. The same tuple attains the prediction in every degree.

This tests the class over which the infimum is taken. [Theorems 1.1 and 1.2][statements] pass this comparison. The paper requires an infimum separately in each degree. The [formal theorem][proof] also covers every infinite field and supplies simultaneous approximation through any finite cutoff. Neither result requires attainment in general. The earlier [field transfer][fields] and [simultaneous bounds][earlier] address other aspects of those quantifiers.

## Three different classes at the same degree

Let $S=\mathbb C[x,y,z]$ and let $S_e$ be its degree-$e$ part. The [truncation rule][series] gives
$$
\left[\frac{(1-t^3)^5}{(1-t)^3}\right]_+
=1+3t+6t^2+5t^3.
$$
The first nonpositive coefficient is $15-5\cdot 3=0$ in degree four. Write $r$ for the matrix size. For five cubic generators $C_i$, consider
$$
 T:(S_1^r)^5\to S_4^r,\qquad (v_i)\mapsto\sum_i C_i v_i .
$$
Both spaces have dimension $15r$. Lean takes the image of the degree-four piece in the quotient by the [full span of polynomial images][definition]. Taking the homogeneous part of degree four selects exactly the linear part of each input vector, as proved in the [graded comparison][projection]. The coefficient is therefore $(15r-\operatorname{rank} T)/r$.

| Allowed generators | Example | Rank of $T$ | Least normalized dimension left |
|---|---|---:|---:|
| Ordinary scalar cubics | $x^3,y^3,z^3,xyz,x^2y+y^2z+z^2x$ | 15 | 0 |
| Cubes of scalar linear forms | Cube each of $x,y,z,x+y+z,x+2y+3z$ | 14 | 1 |
| Cubes of commuting linear matrices of size two | Cube the five matrices below | 30 | 0 |

[Theorem 1.1][forms] permits the whole first class. The size-one case of Theorem 1.2 permits only the second. The [source proof of the obstruction][five] chooses a nonzero conic vanishing at the five coefficient vectors. Applying its differential operator twice annihilates all the products $\ell_i^3 S_1$ but leaves some fourth power nonzero. This rules out rank 15 for **every** scalar-power tuple, including repeated and zero forms. Exact elimination in [check.py](check.py) verifies all three displayed ranks, showing that the lower bound of one is attained. The ordinary-cubic example even has absolute determinant one.

## A witness at size two

Take
$$
 A=\begin{pmatrix}0&y\\-x&-y-z\end{pmatrix},\qquad
 B=A+(x+y+z)I,\qquad
 Y=(xI,yI,zI,A,B),\qquad C_i=Y_i^3 .
$$
The entries of $Y$ are homogeneous of degree one, and the matrices commute because $B-A$ is scalar. The $30\times30$ integer matrix of $T$ has absolute determinant $2916$. Its inverse has common denominator 6.

[The Lean check](Cubes.lean) uses a direct certificate over $\mathbb C$, following the pattern of the [upstream noncommuting example][sanity]. The first three cubes supply every quartic monomial divisible by $x^3$, $y^3$ or $z^3$ in either coordinate. The remaining six monomials have exponent triples permuting $(2,2,0)$ or $(2,1,1)$. For each coordinate and each of those monomials, the proof exhibits ten linear inputs whose image is six times the requested vector. It expands the actual matrix products, cancels six and passes from monomials to all homogeneous quartics. The theorem `least` combines this with the [size-one identity][one], the scalar obstruction and the [predicted coefficient][count] on the original `CommutingTuple` and `normalizedSeries` definitions.

The following all-degree step is a written argument. Below degree three the generators impose no relations. The ten cubic columns are linearly independent over the constants, since multiplying a nontrivial constant relation by $x$ would contradict injectivity of $T$. The normalized dimension in degree three is therefore $(20-10)/2=5$. The degree-four relation space is full and the polynomial submodule of relations is closed under multiplication by the variables. Every higher degree is full as well.

### What does commutation mean?

The [definition][definition] asks that $Y_iY_j=Y_jY_i$ as matrices over $S$. For instance the coefficient of $x$ in $A$ and that of $y$ in $B$ are
$$
 \begin{pmatrix}0&0\\-1&0\end{pmatrix}
 \quad\text{and}\quad
 \begin{pmatrix}1&1\\0&0\end{pmatrix}.
$$
They do not commute. Requiring *all* constant coefficient matrices to commute with one another would exclude every exact zero here. Over $\mathbb C$ their transposes would have a common eigenvector, by successively restricting to a nonzero eigenspace of each commuting operator. The resulting nonzero row $u$ would satisfy $uY_i=\ell_i u$ for linear forms $\ell_i$. Thus $u$ would induce a graded surjection onto $S/(\ell_1^3,\ldots,\ell_5^3)$, forcing at least one unnormalized quartic dimension to survive. This written observation concerns exact attainment. A lower bound of $1/r$ would still permit infimum zero.

## Replay and limits

Use the pinned checkout, Python 3.10+ and Lean 4.34.1 via Elan. Prepare the shared dependencies and run the [replay script](replay.sh).

```sh
SOURCE=/absolute/path/to/crypto-notes
AUDIT=/absolute/path/to/crypto-notes-audit
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build Shared.LinearAlgebra.Subspaces Shared.Algebra.MvPolynomial.Homogeneous
lake env sh "$AUDIT/audit-dec27/form212/replay.sh" "$SOURCE"
```

The [bundler](bundle.py) repacks ten pinned source files through `Froberg.Examples.FiveCubes` and `Froberg.Examples.Coefficients` in dependency order, replacing imports and wrapping sections. The definitions and proof bodies are unchanged. The upstream bundle uses its project lint settings. The separate check treats warnings as errors. With `CubicBase.olean` already on `LEAN_PATH`, `USE_CACHE=1` skips the bundle build. We compared the [first native run](expected.log) to a cached replay, then rebuilt the bundle from the pinned files with prebuilt shared dependencies. The [fresh run](verified.log) matched all seven reports. The [Python log](expected-python.log) comes from independent exact rational elimination. No floating-point rank decision is involved.

The Lean result concerns the least size at degree four over $\mathbb C$. The exact ranks and determinants are Python checks. The use of the main theorems is a source comparison. We did not rebuild the general infimum proof or infer attainment for other degree lists.

[fields]: ../../v1-audit/212/Powers.md
[earlier]: ../new212/README.md
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L34-L45
[forms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L13-L28
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Statements.lean#L14-L28
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/MainTheorems.lean#L19-L43
[series]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L20-L34
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L69-L93
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Background/GradedRings.lean#L112-L139
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Background/GradedRings.lean#L155-L174
[five]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Examples/FiveCubes.lean#L77-L100
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Examples/Coefficients.lean#L15-L46
[sanity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Sanity.lean#L60-L101
