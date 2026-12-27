# Note 212 · Could a change of field break the weak Fröberg bound?

**No counterexample found to Theorem 1.1.** The quotient can have different dimensions in different characteristics, even before the prediction reaches zero. But a violation in any field would give a violation over the rationals with bounded integer coefficients. The argument below also explains why the proof need not assume that generic forms attain the prediction.

## A test where the field matters

In eight variables take the eight squares $x_i^2$, the quadric $\sum_{i<j}x_ix_j$ and the sextic $x_1\cdots x_6$. The raw prediction is

$$
K=(1+z)^8(1-z^2)(1-z^6)=1+8z+27z^2+48z^3+42z^4+0z^5-43z^6+\cdots .
$$

[Exact row reduction](check.py) gives these quotient dimensions.

| Degree | Raw coefficient | Truncated prediction | $\mathbb Q$ | $\mathbb F_2$ | $\mathbb F_3$ | $\mathbb F_5$ |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 42 | 42 | 42 | 43 | 50 | 42 |
| 5 | 0 | 0 | 0 | 8 | 27 | 1 |
| 12 | 42 | 0 | 0 | 0 | 0 | 0 |

A hand check covers degree four in every characteristic. After dividing by the squares, multiplication by the quadric sends 28 pair coefficients $c_{ij}$ to the sums of the six coefficients inside each four-element set. For a kernel vector, comparing two such sets with three common indices shows that $c_{ia}-c_{ib}$ sums to zero on every triple outside $\{a,b\}$. Comparing triples shows these differences are constant in $i$, and three times that constant is zero.

Outside characteristic three all pair coefficients therefore equal one scalar $c$ with $6c=0$. The kernel has dimension one in characteristic two and zero elsewhere in this case. In characteristic three the pair coefficients are precisely $u_i+u_j$. Indeed, fixing vertex 1 gives $c_{ij}=c_{i1}+v_j$ for distinct $i,j\ne1$, and symmetry makes $v_j-c_{j1}$ constant. Split that constant equally between the two endpoints and take the opposite half at vertex 1. Every such assignment works and determines the eight $u_i$ uniquely. Subtracting the rank from 70 gives the table.

In degree 12 every monomial contains a square. A rule that kept later positive coefficients would give a false bound here. Both [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L13-L28) and [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L20-L34) stop permanently at the first **nonpositive** coefficient, including zero.

## A finite test for a hypothetical failure

Fix a degree $D$ before the cutoff. Write $C=\dim S_D$. By the [proved rank identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Sanity.lean#L140-L167), failure means that the matrix of monomial multiples has rank at least $r=C-K_D+1$. Here $1\le K_D\le C$. Removing a factor $1-z^d$ divides by it, summing earlier coefficients at spacing $d$ and preserving positivity through $D$.

Replace every form coefficient by its own indeterminate. A nonzero $r\times r$ minor at the alleged failure is a nonzero polynomial over the integers, even if the witness lies in a finite field. Its degree in each indeterminate is at most $r$. Repeated univariate interpolation guarantees a nonzero value on the grid $\{1,\ldots,r+1\}$ in every coordinate over $\mathbb Q$. Those integer forms violate the same bound. This proves the [paper's implication from characteristic-zero generic equality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/intro.tex#L30) degree by degree. A nonzero minor would also survive at the generic point. It requires no generic point over the original finite field.

For fixed $m\ge n$ and degrees, one only needs $D\le\sum_{i=1}^n(d_i-1)$ after sorting the degrees. The first $n$ factors cancel the denominator to give a polynomial of that degree. Each extra factor can only move the first nonpositive coefficient earlier or leave it unchanged. This also shows why padding with zero or repeated generators cannot create a violation. If $m<n$, appending $n-m$ forms of degree $D+1$ preserves any failure at $D$. With no variables the quotient has Hilbert series 1 and so does the prediction. With no equations the untruncated series is the polynomial ring's [Hilbert series](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Sanity.lean#L116-L125).

## What the proof uses

The [formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Statements.lean#L14-L19) quantifies over every field and every homogeneous tuple with positive assigned degrees, including zero forms. The [quotient dimension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L68-L74) is taken on the image of a finite-dimensional graded piece. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/MainTheorems.lean#L35-L43) extends the actual forms to the algebraic closure **of the same field**. The [comparison](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Background/ChangeOfRing.lean#L58-L73) goes in the required direction. Extension preserves the ranks of all these matrices.

The [infimum has witnesses arbitrarily close to it](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/GrowthOfQuotients/AdmissibleModules.lean#L120-L140). [Induction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Induction.lean#L31-L65) identifies it with the truncated series, using [positivity in earlier degrees](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Induction/Step.lean#L28-L32) to rule out a later revival. [Comparison to ordinary forms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Duality.lean#L143-L153) only needs a lower bound. No equality for generic ordinary forms or attainment of a matrix infimum is assumed.

Run `python3 -B check.py` and compare [check.log](check.log). The finite replay treats the displayed example. The general reductions are written arguments. This was a source review without a new Lean build.
