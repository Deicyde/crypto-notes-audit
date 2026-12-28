# Note 192 · Can the reduction be executed without first constructing enormous names?

**Yes.** In [finding 54](../../note-192/Names.md) a single index for $x^{64}$ in the selected reduction takes roughly 678 petabytes. [Renaming the result](../../audit-dec27/dense192/README.md) preserves solutions but can incur that cost first. Our [executable construction](compile_words.py) produces the **entire** instance for $x^{64}$ in 109,373 bytes of compact JSON. It never generates the large names. This removes a possible obstacle to the [paper's Theorem 1.2][paper]. The original [Lean statement][theorem] requires computability and sets no size limit.

The construction below uses only two constants and works in every larger alphabet as well. Even the contents of all designated words can be chosen arbitrarily at any permitted lengths. The equation is [strictly regular][strict]. Its size is polynomial in the explicitly listed input dimension, terms and binary lengths of the coefficients and exponents. This bound concerns the instance. A word in a satisfying assignment can still be enormous.

## A square with 236 new variables

For any nonnegative input $t$, let $s$ be a new natural output. Put $K=2\cdot 10^{13}$. Instead of the [three large squares][old], apply the [large-square test][square] once to the two affine expressions

$$
u=K+t,\qquad v=s+2Kt+K^2.
$$

Its hypotheses $u\ge K,v\ge0$ hold even at zero. Its conclusion $v=u^2$ is equivalent to $s=t^2$. Here is the complete variable count.

* Four arithmetic names represent $s,\delta,y,z$. Set $x=v+\delta$ in the [definition of the bound][bound]. This represents precisely the choices $x\ge v$.
* For $j=0,1,2$, take $(x,y,z+j)$ and its [two linear images][links]. For each of these nine triples $P$, take two copies of the [six border equations][templates] with initial letters $abb$ and $bab$. That uses $9\cdot2\cdot12=216$ fresh names.
* For $j=0,1,2,3$, take the two divisibility equations with parameters $U=u+j$, $V=v+ju$. That uses $4\cdot4=16$ fresh names.

Prescribe **all** 232 local word lengths. In each border copy use $|A_i|=|B_i|=P_i-300u$, $|L_i|=\sum_{k\ne i}P_k$ and $|V_i|=|L_i|-1$. The [Lean structure][border] omits the last prescription, which follows by taking lengths in its first equation. Each component now has equal lengths on its two sides, both $\sum P_i-300u$. The [two-letter test][two] is exact because the corresponding words in the two copies have equal lengths and can be zipped. For divisibility prescribe $|X|=|Y|=U-1$ and $|Z_1|=|Z_2|=V$. Again the extra equality for $Y$ follows from the [first component][divides].

Thus the sides can be concatenated safely. The alternative prescriptions force every boundary, blocking the [false solution obtained without alignment](README.md). Each local name occurs exactly once per side. Put the designated and arithmetic names once each in a common prefix. Its contents always cancel. This proves both directions using the note's square and word lemmas.

## From one square to the full polynomial

Read a positive exponent starting with the leading one. Each following bit squares the current power and a one bit also multiplies by the input. To impose $w=tr$ for two previously computed lengths, introduce the three squares of $t,r,t+r$ and the linear equation $2w+t^2+r^2=(t+r)^2$ using their output names. Thus each bit costs a bounded number of variables and rows. Products of powers use the same rule. One last affine equation sums the monomials with their signed coefficients. Exponent zero contributes one, including at zero. A constant polynomial needs no gates. For zero variables the unique empty tuple passes exactly when the constant vanishes.

Induction over these operations fixes every output length in any solution. Conversely the correct lengths allow the witnesses for the individual operations to be chosen independently, since only arithmetic names are shared. This gives the exact projected set of zeros. Unlike the [suffix construction][suffix], the number of operations is linear in the total number of exponent bits and terms. Names are allocated consecutively. The constants inside the operations are fixed and only the last sum needs the input coefficients.

## What was checked

For $x^{64}$, $x^{64}-1$ and $x^{64}-2$, the output has six square operations, 1,417 names, 1,789 tokens per side and 1,393 constraints. The zero sets are respectively $\{0\},\{1\},\varnothing$. [The test](compile_words.log) reads each serialized result back, compares both token lists against independently specified templates and checks every affine row. After removing the unit coefficient of each local length, testing zero and the 25 coordinate vectors determines the remaining affine form exactly. The test also checks 98 other input points, including nullary polynomials, cancellations and unused variables.

[Compact.lean](Compact.lean) proves the concatenation and length lemmas, the shift given an exact large-square test, the product and binary step, and an independent word construction from the [nested inequalities][nested]. In the two positive examples the successive square inputs are always zero or always one. For **both**, Lean checks all nine triples after 39 descent steps by kernel computation. Reversing the steps constructs actual words. If $W=LU_3=U_3a_3V_3$, then $LW=Wa_3V_3$. This gives the new longest border $W$ and preserves the other required borders. These words need never be expanded in the test.

[Fourteen axiom reports](Compact.log) show only standard axioms. The full compiler, its correspondence with the templates and the size analysis above are checked by inspection and tests. The general reverse implication from word solutions to the square identity uses the upstream lemmas. We did not rebuild the upstream project.

Run with Python 3.10+ and Lean 4.34.1 with the pinned Mathlib available.

~~~sh
python3 -I -B compile_words.py | diff -u compile_words.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Compact.lean | diff -u Compact.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/intro.tex#L19-L23
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Statements.lean#L33-L42
[strict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L46-L79
[old]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Arithmetic.lean#L67-L78
[square]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Squares.lean#L102-L119
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Squares.lean#L15-L19
[links]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/cubic.tex#L3-L9
[templates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L91-L107
[border]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/ThreeBorders.lean#L38-L51
[two]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L60-L82
[divides]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Translation.lean#L18-L40
[suffix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Reduction.lean#L19-L49
[nested]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/tex/borders.tex#L83-L103
