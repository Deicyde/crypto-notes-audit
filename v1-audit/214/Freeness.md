# Note 214 · When can the parameters be set to zero?

**For the square matrices in Theorem 1.3, independence at the final exponent survives setting the parameters to zero exactly when each row and column has a single nonzero entry.** Thus early substitution would invalidate the comparison of routes even on a two-by-two input. The [paper][compare] and [Lean proof][combine] both cancel first. We found no gap in that order of operations.

## A test on every square input

Work over a field of characteristic zero. [Theorem 1.3 uses Theorem 4.1][split] with all multiplicities and capacities one. Write $Y=\prod_i y_i$ and $L=\prod_j\ell_j$ for the products of the variables and row forms. A basis $B$ selects $n$ independent forms from the $2n$ indexed forms. By [the definition of the fraction][def] and [the choice of exponents][exponents], the final generator is

$$
g_B=\frac{L}{Y f_B}=\frac{\prod_{e\notin B} f_e}{Y^2}.
$$

Take a basis of the span of these fractions over the ground field. [Lemma 5.3][free] concerns their independence under operators with parameters. What if we require this after specialization, under ordinary constant-coefficient derivatives?

For $n\ge1$ apply $D=\prod_i \partial_i^{n-1}$. Every numerator monomial other than $Y$ has some exponent between 2 and $n$. After division by $Y^2$, differentiating in that variable kills it. Consequently **every** $Dg_B$ is a scalar multiple of $D(1/Y)$. If the span has dimension at least two, this gives a nontrivial operator relation in any chosen basis, even if all these multiples vanish.

A row with two or more nonzero entries forces that dimension. Replace one variable in the coordinate basis by that row, choosing a variable with nonzero coefficient. The ratio of the two fractions is a variable divided by a nonproportional form. Otherwise the nonzero generalized diagonal forces one entry per row and column. All final fractions are then multiples of $1/Y$, whose distinct derivatives are nonzero multiples of distinct Laurent monomials. The empty matrix also works.

## A sharp obstruction

For every $n\ge2$, use $n-1$ all-ones rows and last row $(1,\ldots,1,1-n)$. Its permanent is zero by last-row expansion. Any entry in that row and its complementary all-ones matrix give a valid split. At $n=2$ the coordinate-basis fraction is $1/y_2^2-1/y_1^2$.

For **any** matrix without zero entries and with zero permanent, the operators killing the coordinate-basis fraction $L/Y^2$ are exactly the multiples of $D$. The least possible order is therefore $n(n-1)$.

Indeed the coefficient of $Y$ in $L$ is the permanent, so $D$ works. For the converse, take an operator with a term $\partial^\alpha$ having $\alpha_i<n-1$ for some $i$. Choose that term with least $i$-order. The numerator contains $y_i^n$ with nonzero coefficient. Its contribution after division and differentiation survives, since $\alpha_i\le n-2$. Another term $\partial^\beta$ acting on a numerator monomial $y^b$ could hit the same powers only if

$$
b+\alpha=n e_i+\beta.
$$

Since $\beta_i\ge\alpha_i$ and $\sum b_j=n$, this forces $b=n e_i$ and $\beta=\alpha$. Thus the contribution cannot cancel.

## Why the proof survives

Lean [spans by standard fractions][span] and [establishes ordinary independence at exponent zero][bv]. For the final exponent $w$, it [translates the parameters by $-w$ and multiplies by $f^{-w}$][shift] before extracting a lowest parameter coefficient [at exponent zero][ind]. This translation is invertible. Evaluating at zero would lose information.

Let $C$ send operator coefficients to their combination of final fractions. Before specialization $C$ is injective. Suppose $C(a)=pz\cdot g$ and a second route gives $C(b)=q\cdot g$, with $p=\lambda(X)$ prime and $p\nmid q$. Then $qa=pzb$, so $a=pc$ componentwise. Here $p$ [acts by multiplication][action] on the polynomial ring of parameters over rational functions, so it cancels and $C(c)=z\cdot g$. This works for each occurrence of every bad factor, retaining the original surviving multiplier. The proof [specializes only then][combine]. At that point [one surviving fraction suffices][keep].

## Replay and limits

[Free.lean](Free.lean) verifies cancellation for an injective coefficient map with arbitrary repeated prime factors, and the two exponent arguments. [poles.py](poles.py) checks 28,072 bases on 1,969 admissible ternary matrices through size three up to row signs, 530 normalized sign matrices, and the dense family through size nine. It checks triangular minors and zero columns among 3,240 derivative columns in dimensions two through four. The general Laurent calculation and application to the source are written arguments. The checks do not rebuild the upstream proof.

~~~sh
python3 -I -B poles.py | diff -u poles.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Free.lean | diff -u Free.log -
~~~

[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Splitting.lean#L22-L54
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/Fractions.lean#L31-L46
[span]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/BrionVergne.lean#L25-L46
[bv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/BrionVergne.lean#L143-L175
[ind]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/Independence.lean#L43-L69
[shift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/Parameters.lean#L167-L182
[action]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/Parameters.lean#L128-L135
[combine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/AllRoutes.lean#L64-L84
[keep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/ReadingOff.lean#L65-L73
[free]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/proof.tex#L65-L86
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/proof.tex#L111-L123
[exponents]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/proof.tex#L89-L93
