# Note 214 · Can protecting a row lose an exponent vector?

**No.** In Theorem 4.1 protecting one row leaves exactly the same set of attainable exponents, even with repeated rows, zero column capacities or spare capacity. This also confirms the specialization to the main splitting theorem. The choice of the determinant rows can, however, depend strongly on the requested exponents. One family of invertible matrices of order $4t$ needs exactly $2^t$ different row sets to cover all possible targets, even with complete freedom to adapt the columns.

This checks a different step from the [comparison of discard rules](../../v1-audit/214/Extraction.md). There the question concerns one candidate after the route argument. Here we track the union of **all** possible output supports, allowing the candidate to change when a row is protected. We found no error in the numbered statements.

## What the quantifiers allow

The [paper][paper] assumes a characteristic-zero field, positive row multiplicities $b_j$ and nonnegative column capacities $c_i$. For each set $S$ of rows let $N(S)$ be the columns that occur in them. For a minor on row and column sets $J,I$ with nonzero determinant the output polynomial is

$$
P_{J,I}=\prod_{i\in I} y_i\prod_j\ell_j^{b_j-[j\in J]}.
$$

The [Lean definitions][defs] use nonzero coefficients throughout. The [statement][statement] permits either one designated row or none. That choice is made before the two embeddings describing the minor. Its [proof][proof] includes the empty row type. With no rows the unique exponent vector is zero and the empty determinant is one.

Fix any such designation. Allow **every** minor with nonzero determinant whose row set avoids the designated row, before imposing any capacity bound. A nonnegative integer vector $d$ occurs in the support of at least one allowed $P_{J,I}$ if and only if

$$
\sum_i d_i=\sum_j b_j,\qquad
\sum_{i\in N(S)}d_i\ge\sum_{j\in S} b_j
\quad\text{for every row set } S.
$$

**Necessity.** A nonzero determinant supplies a nonzero permutation term. Charge its chosen column to each removed row. For any surviving monomial, each remaining copy of a form contributes one variable in that row's support. Thus exactly the right number of units is spent overall and at least the required number within every neighborhood. Cancellation can remove terms, but cannot create a term with another allocation. This direction works over every field.

**Sufficiency.** Apply Theorem 4.1 again with capacities equal to $d$ and with the desired row protected. The resulting monomial has exponents at most $d$ coordinate by coordinate. Necessity gives the same total degree, so every coordinate equals its upper bound. This implication uses the original theorem as a premise.

For fixed capacities $c$, the attainable outputs are exactly the vectors in this display with $d\le c$ coordinate by coordinate. A different row designation can change the minor and the numerical coefficient. For instance, the forms $x+2y$ and $3x-6y$ have zero coefficient of $xy$ in their product. Protecting the first row gives possible nonzero coefficients $1,2$ for $xy$. Protecting the second gives $3,-6$. In either case the unprotected row can be removed with either column.

For general capacities $c$, existence of an output term bounded by $c$ is equivalent to the Hall inequalities on $c$. The [formal extraction][proof] never needs to keep a single minor as $c$ changes.

## Why the downstream steps work

* [Theorem 1.3][split] takes a square matrix with a nonzero generalized diagonal. With every multiplicity and capacity one, the only possible exponent vector is all ones. Its coefficient is exactly the permanent on the complementary rows and columns. [The formal reordering][reorder] uses two independent permutations. In this application no search over a family of exponent vectors is necessary.
* [The counting argument][count] may choose a row that belongs to every tight set and then protect it. The protected row keeps all its copies. Every other row has one extra copy to start with, so the prescribed product divides the resulting polynomial. Only one surviving term within the capacities is needed. This is the route to Theorem 1.2. The [single-variable variant][single] used for graph weights instead restores any removed one-variable rows using the chosen column factors.
* Protecting two specified rows would be a stronger statement. For $x+y,x-y$ with both capacities one, protecting both would leave only the empty determinant. The product $x^2-y^2$ loses the required $xy$ coefficient. A one-row determinant restores it.

## How many choices of determinant rows are needed?

Fix a matrix and any one protected row, or leave all rows available. Call a row set sufficient for a target when **some** choice of equally many columns gives a nonzero determinant and a nonzero coefficient at that target. In every block take these four rows, with multiplicities one, in the variable order $x,y,u,v$.

$$
x+y,\quad x-y,\quad x+u+v,\quad x+u-v .
$$

The determinant is four. Take a block diagonal sum of $t$ copies with separate variables. The determinant of any successful minor matches rows to columns within each block. Thus it selects equally many of each in every block, and the output polynomial factors over the blocks.

There are two special targets per block.

* For $x^4$ the chosen column factors can include only $x$, so at most one row is selected.
* For $xyuv$ at least one row from **each pair** must be selected. If the first pair remains intact, no selected row uses $y$, so $y$ cannot be a selected column. The only remaining occurrence of $y$ is through $x^2-y^2$, which cannot supply exponent one. The same argument with $(x+u)^2-v^2$ applies to the other pair.

The two targets are attainable. Use no row for the first. For the second choose one unprotected row per pair and columns $y,v$. The remaining two forms supply $xu$ with coefficient one. The $2^t$ binary strings choosing between these targets therefore force $2^t$ distinct row sets.

Conversely, in each block fix one unprotected row from each pair. The empty row set handles $x^4$. For any other feasible target, an allocation to the four rows exists by the Hall inequalities, or by necessity above. Each pair has two slots with identical support. One slot from each pair can be chosen with distinct variable names, since the supports intersect only in $x$ and at least one occurrence differs from $x$. Assign the chosen slots to the fixed rows. The resulting two-column minor has exactly one nonzero permutation term. The remaining two forms also have a unique allocation of their remaining two variables, up to identical copies of $x$. Their coefficient cannot cancel. This covers every target with just the two row sets per block, as claimed.

One can even require all capacities to be positive if rectangular matrices are allowed. Append the singleton rows $y,u,v$ to each block and add one to the corresponding three target coordinates. Each such row contributes its variable whether it stays in the product or enters the determinant, where its column is forced. Expanding along those rows leaves the original minor. The two targets now have $x$ exponents four and one, so both shifted capacity vectors are strictly positive and tight. Removing that common factor proves the lower bound. The same row choices cover every feasible exponent vector, including those missing $x$ when its capacity has slack.

This measures the number of row choices needed **across inputs**. It gives no running-time lower bound for any one input.

## Reproduction and limits

Use Lean 4.34.1, Python 3 and absolute paths to the pinned source and audit checkouts.

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build List123.Refined
lake env sh "$AUDIT/audit-dec27/exact214/replay.sh" "$SOURCE" > fresh.log
diff -u "$AUDIT/audit-dec27/exact214/verified.log" fresh.log
~~~

[Support.lean](Support.lean) imports the source proof. It checks the total and subset counts with the original polynomial support, determinant and row form definitions. The final three theorems instantiate the implications with the source's proof of Theorem 4.1. [Block.lean](Block.lean) separately checks the four-row example by integer arithmetic in the Lean kernel and proves the binary distinction from the local count constraints. The identification of that recursion with ordinary coefficients, factorization into blocks, the row-set upper bound and the positive-capacity extension are written arguments.

[check.py](check.py) independently compares ordinary integer polynomial expansion and signed permutation sums with the exponent sets defined by the inequalities. Matrix entries range over $-1,0,1$. The dimensions and maximum row multiplicities are listed in the script. It checks 29,281 instances and 113,271 protected or unrestricted unions, including empty types. [Finite results](check.log), [21 Lean reports](expected.log) and [fresh replay](verified.log).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/forms.tex#L5-L24
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L49-L77
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L71-L78
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Refined.lean#L100-L128
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/intro.tex#L34-L47
[reorder]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Splitting.lean#L38-L70
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L31-L76
[single]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Criterion.lean#L77-L103
