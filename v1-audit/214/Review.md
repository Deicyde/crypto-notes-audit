# Note 214 · Must the deleted rows and columns match?

**The distinction changes the answer, and the source gets it right.** The paper and Lean both let the two index sets differ. Requiring one common set would make Theorem 1.3 false. The graph and counting statements also survive the checks below.

## A matrix that separates the two readings

Consider this integer matrix over the rationals.

$$
A=\begin{pmatrix}
0 & -1 & -1 \\
-1 & 0 & -1 \\
-1 & 1 & 0
\end{pmatrix}.
$$

The two cyclic permutations give products $-1$ and $+1$. Both permutations have positive sign. Every other permutation hits a zero. So a nonzero generalized diagonal exists even though the determinant and permanent of the full matrix are both zero.

* A common row and column set of size zero or three would require one of those full quantities to be nonzero.
* A common set of size one has a zero determinant. Size two leaves a zero diagonal entry as the complementary permanent.
* Instead take row one and column two, numbering from one. The selected entry is $-1$. The remaining rows two and three and columns one and three give $\left(\begin{smallmatrix}-1&-1\\-1&0\end{smallmatrix}\right)$ with permanent $1$. This is a valid witness.

Thus the example refutes only the extra requirement that the two sets coincide.

## Reading the formal conclusion in both directions

The [written theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/intro.tex#L34-L41) chooses row and column sets of the same size. The [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L58-L63) uses [two separate bijections](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L51-L59) from a disjoint union of two finite sets to the index set. Taking the image of the first part under each bijection gives the two chosen sets. Injectivity prevents overlap with the corresponding second part. Surjectivity makes each second part exactly the complement. Conversely, order each chosen set and each complement separately. The two concatenations give the required bijections. Changing the order can only change the sign of the determinant and leaves the permanent unchanged. The empty determinant and permanent both equal one.

The [proof handles an empty row set](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Splitting.lean#L22-L31) and [constructs the two reorderings separately](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Splitting.lean#L45-L71). A permutation of columns in the premise permits every generalized diagonal, including those avoiding the ordinary diagonal in the example.

## Does the passage to graph weights narrow the claim?

**Theorem 1.1.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/intro.tex#L9-L14) assigns a set of three distinct reals to each edge and an arbitrary initial real to each vertex. [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L15-L21) defines the list and the output on every unordered pair. Only actual edges carry a size or membership requirement. Extend the input arbitrarily to nonedges, even by empty lists, then restrict the output to edges. The reverse implication uses the restriction of the input and any extension of the output. [Neighbor sums](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L20-L28) never inspect a nonedge. The degree test excludes exactly isolated edges, while allowing isolated vertices. The proof [fills in unused lists internally](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/EdgeForms.lean#L64-L77) and [takes a listing of every edge](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/OneTwoThree.lean#L29-L39). It retains the initial weights.

**Theorem 1.2.** The [paper's count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/intro.tex#L20-L26) and [Lean's premise](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Statements.lean#L40-L47) both range over every nonempty subset of indexed conditions. [Each variable is counted once](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Definitions.lean#L72-L85) if its coefficient is nonzero in at least one selected row. Nonempty lists and nonempty subsets make both natural-number subtractions exact. A zero row fails the singleton test. An empty family has a solution by choosing any entry in each list. If identical conditions are first merged, applying the criterion to one representative of each also solves the repeated conditions.

## Independent checks

Run `python3 -B blocks.py` and compare [blocks.log](blocks.log). [The checker](blocks.py) uses row expansion for the set formula and a signed or unsigned permutation sum for the ordered blocks. It compares **all successful pairs of index sets**, including empty sets, over all 19,768 matrices of orders zero through three with entries in $\{-1,0,1\}$. Exactly 32 have a generalized diagonal and allow only solutions with different row and column sets. No witness sets disagreed.

With zero initial weights, an isolated edge has no valid weighting. A triangle with lists written as $[0,0,1]$ has only two distinct options and no solution. Three distinct choices give six solutions. These controls test the importance of two explicit hypotheses. The general comparisons above are written arguments. The finite computations do not establish the universal theorems. See also the [earlier graph count review](../../proof-scope/Graph214.md).
