# Note 214 · Can the formal proof throw away a surviving coefficient?

**No. The paper and Lean keep exactly the same witnesses in Theorem 4.1.** This holds separately for every candidate, including candidates that avoid the designated row. We tested the distinction because the [formal proof][discard] explicitly uses a larger class of functions to discard. Its [last implication][last] only needs one direction of the equivalence below.

The checks on the way to this step address three separate questions.

* [Can one exponent increase require exponentially many distinct factors?](Raising.md) Yes, even on a matrix with ones on the diagonal.
* [Can a single route pass the test for all factors?](Routes.md) The triangle already requires three routes using the starts in the paper.
* [Can the proof specialize the parameters before comparing routes?](Freeness.md) On square inputs that would lose independence whenever any row has more than one nonzero entry. Both proofs compare first.

## The two rules

Write the [final fraction][paper] as $g=p(y)/\prod_i y_i^{c_i+1}$. The assumptions $b_j\ge1$ ensure that its [numerator][numerator] is a polynomial, even for a basis containing row forms. The paper keeps $g$ if at least one monomial has all exponents strictly negative after division. Lean keeps it if **no nonzero constant-coefficient differential operator kills it**. For example, the derivative in direction $(1,-1)$ kills $1/(x+y)$, which is outside the space of Laurent polynomials in $x,y$. The distinction on rational functions is real.

For all polynomial numerators over any field of characteristic zero, the following are equivalent.

1. Some exponent vector $d$ in the support of $p$ satisfies $d_i\le c_i$ for every $i$.
2. The single mixed derivative $\prod_i\partial_i^{\max(0,\deg_i p-c_i)}g$ is nonzero, with the identity operator used for the zero numerator.
3. Every nonzero constant-coefficient differential operator applied to $g$ gives a nonzero result.

For the first two conditions, the displayed derivative kills every term with at least one nonnegative exponent. It takes the all-negative terms to distinct all-negative terms with nonzero coefficients. Thus it even recovers the exact set of surviving exponents after translating back.

## Why a more complicated operator cannot cancel everything

Choose a componentwise minimal $d$ among the witnesses in condition 1. If $g$ were discarded, multiplying it by $y^{c-d}$ would keep it discarded. Indeed if $Dg=0$, then $D^2(y_i g)=0$ because the commutator with multiplication by $y_i$ is another constant-coefficient operator and commutes with $D$. This is the [closure argument][closure] used upstream.

The chosen term is now its nonzero coefficient times $1/\prod_i y_i$. Every other term has some nonnegative exponent by minimality. Each of those terms is discarded, and their sum is discarded by multiplying annihilators. Subtraction would then discard the simple reciprocal. This is impossible. Its different partial derivatives are nonzero multiples of distinct Laurent monomials, as also follows from the formal [basis lemma][basis]. This proves condition 3. Condition 3 implies condition 2 by taking the displayed mixed derivative.

For example, take rows $x+y,x-y$, both of multiplicity one, and the variable basis. With capacities $(1,1)$, the fraction is $1/y^2-1/x^2$, killed by $\partial_x\partial_y$. With capacities $(2,1)$, it is $1/(xy^2)-1/x^3$. Its simple reciprocal coefficient is still zero, but multiplying by $y$ isolates $1/(xy)$ modulo discarded terms. Both capacities satisfy Hall. So testing only the coefficient of the simple reciprocal would miss a valid witness when the total capacity exceeds demand.

## Verification and limits

[The Lean check](Extraction.lean) proves the equivalence of conditions 1 and 3 and specializes it to every [target fraction][numerator]. It uses the upstream direction from condition 3 to condition 1. The converse uses the basis lemma and closure under multiplication, without assuming any splitting theorem. The [four axiom reports](Extraction.log) also include the upstream refined splitting theorem. [The source combiner](combine.py) takes 28 pinned modules in dependency order, removes their import lines and encloses each body in its own section. This checks their combined source with one Mathlib import. It does not reproduce Lake's separate compilation or rebuild the rest of the repository. The combined file had SHA-256 `91f1b8539f7ca5f4b5ede630ac891ba87a21e07126c3509ed3459932d3b26e79`.

[The independent derivative test](mixed.py) examines all nonzero two-entry rows over $\{-1,0,1\}$ up to sign, with two labelled rows, multiplicities one to three and capacities zero to four. Among 1,634 instances satisfying Hall, [8,070 candidate fractions](mixed.log) gave identical exponent sets by the two calculations. Of 7,444 kept fractions, 3,960 lost some terms. There were also 203 inhomogeneous tests. The general mixed derivative formula is a written argument.

Run in this directory with the pinned checkout at `$SOURCE` and the Lean search path set for its Mathlib dependencies.

~~~sh
python3 -I -B mixed.py | diff -u mixed.log -
tmp=$(mktemp -d)
python3 -I -B combine.py "$SOURCE" > "$tmp/Combined.lean"
shasum -a 256 "$tmp/Combined.lean"
export LEAN_PATH="$tmp:$LEAN_PATH"
check_lean() {
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true "$@"
}
(cd "$tmp" && check_lean -o Combined.olean Combined.lean) &&
  check_lean Extraction.lean | diff -u Extraction.log -
~~~

[discard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/ReadingOff.lean#L4-L27
[last]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Refined.lean#L84-L121
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/proof.tex#L120-L137
[numerator]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Refined.lean#L71-L82
[closure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/ReadingOff.lean#L31-L63
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/lean/List123/Identity/BrionVergne.lean#L177-L181
