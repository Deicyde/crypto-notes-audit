# Note 184 · The two verifiers cannot share a good proof

**The difference changes acceptance on actual satisfiable circuits.** Align the two constructions as below. If a table is rejected with probability at most $2^{-52}$ by one, the other rejects that same table with probability **above 12.4997%**. A perfect proof of either system fails almost every vanishing test in the other. This concerns the uniform constraint lists, before the conversion to fair coins. It is independent of inactive queries and [sampling](README.md).

In fact the two tables must differ on more than **99.9984% of positions** if each meets that threshold for its own verifier. The [authors disclose](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/README.md#L37-L42) the change of curve construction and the use of five terms for arbitrary binary gates. The separation here persists even when every gate is NAND and the curve construction is held fixed.

The [published theorem][paper] and [Lean statement][statement] both survive. They ask for a construction and a suitable proof for each satisfiable input. They never require the constructions to have interchangeable proof tables. The [companion reduction][companion] takes a single system with these properties.

## Compare identical spaces

Take a circuit with inputs and two-argument NAND gates, no primitive constants, and a designated input or gate as output. For instance take one input and the NAND of that input with itself. The assignment zero satisfies this circuit. Use the [formal construction's][build] field, cube dimension, wire names and coordinates. In the text use the same names for inputs and gates and leave the two formal constant names $b,c$ unused as circuit wires. Use the [appendix version][appendix] of the printed construction with the same generating vectors and the same off-diagonal basis. Renumbering the generators to put the standard basis first leaves their uniform law unchanged. These choices are allowed in the paper. Identify the table positions through the same linear coordinate map. This comparison does not require equality with a separately chosen tower of curves or a statement about arbitrary permutations of the proof alphabet.

Both systems have the same consistency tests, first-coordinate degree test and certificate shift $Z$. But [the paper][arith] enforces a bit equation at **every** name and places the output equation at $(o,p,o)$ for $p\ne o$. [Lean][equations] gives the two constant wires their own equations, tests bitness directly only on input wires and puts the output equation at $(o,b,c)$. The output name $o$ differs from both $b,c$. These are changes to nonzero coefficients. The [vanishing test][tests] compares the left side at the first three coordinates of the symbol to the same difference of two fourth coordinates.

## Why the difference cannot vanish

Let $A$ be any function on the matrix block space $V$ of degree at most nine along at least $7/8$ of the block directions. Put $D=\Phi_A^{\rm paper}-\Phi_A^{\rm Lean}$ on $V^3$. Write $b,c$ also for their diagonal corner matrices. At each triple of corners, the [extension by minors][identity] returns the equation stored there. In characteristic two this gives
$$
D(b,b,b)=A(b)^2,\qquad D(c,c,c)=A(c)^2+1.
$$
If $D$ were identically zero, we would have $A(b)=0$ and $A(c)=1$.

Now fix blocks two and three at $c$. Only equations whose last two names are both $c$ survive. Indeed the minor extension of the indicator of a triple factors as the product of the three single-block indicator extensions. This follows by expanding in [principal minors][minors] and taking the determinant of a block diagonal matrix. The paper leaves the bit equation at $c$, and Lean leaves only its constant-one equation. No gate outputs the constant wire. If $L_c$ is the extension of the indicator of corner $c$, then
$$
D(M,c,c)=L_c(M)(A(M)+1).
$$
The first factor is nonzero at $c$ and has degree at most one along the directions. The second is nonzero at $b$ and has degree at most nine along at least $7/8$ of them. By the [distance lemma][distance], their zero sets cover at most $(2+18)/q<1$ of $V$. This contradicts the assumed identity. Looking only at Boolean corners would miss this obstruction.

Each coefficient extension has degree at most three along the triple directions. Thus $D$ has degree at most $3+9+9=21$ whenever all three directions are good for $A$. Their probability is at least $(7/8)^3>1/2$. The [product directions][space] are evading with parameter $5/\ell<1/4$. The same distance lemma gives
$$
\Pr_M[D(M)\ne0]\ge 1-42/q.
$$

## From identities to acceptance

If either verifier rejects with probability at most $2^{-52}$, each of the eight tests rejects with probability at most $2^{-49}$. Apply [the witness decoder][decode] to the three shared consistency tests and shared first-coordinate degree test. It gives an $A$ as above for which, at a uniform position $(M,v)$, each of the first three coordinates differs from $A(M_i)$ with probability at most $2^{-17}$.

Couple the two vanishing tests at this same position. Whenever the first three coordinates agree with $A$ and $D(M)\ne0$, the two tests cannot both pass because their right sides coincide. Subtract the three error probabilities and the first verifier's vanishing rejection. Since the other verifier chooses this test one time in eight, its overall rejection is at least
$$
(1-42/q-3\cdot 2^{-17}-2^{-49})/8>0.124997.
$$
For a perfect table the consistency tests identify the same function exactly. Every interpolation test passes, so its restriction to each tested nonzero line is a polynomial of degree at most nine. Fix ten distinct sample points on the line and use each other point in turn as the target. The zero direction is constant. Thus the perfect case gives the sharper bound $(1-42/q)/8$.

## How many table entries have to change?

Take **any two tables**, one for each aligned system, with respective rejection probabilities at most $2^{-52}$. They must differ on **more than 99.9984% of positions**, where one position holds four field elements. This is a lower bound on the fraction of symbols that differ, not on the number of underlying bits. It holds even if both proofs encode the same satisfying assignment.

Decode $A,G$ separately for each table. In addition to the first three error bounds above, [the certificate decoder][gdecode] puts its fourth coordinate within $2^{-17}$ of $\langle v,G(M)\rangle$, with $G$ of degree at most nine along at least $7/8$ of the triple directions. Both decoded pairs satisfy their respective identities exactly. To see this at the inclusive endpoint, the [soundness proof][sound] bounds the fraction of failed identities by $2^{-49}+5\cdot2^{-17}$. A nonzero discrepancy would fail on at least $1-42/q$ by the same distance argument, since $(7/8)^3-1/8>1/2$. The argument uses only the degree bounds on the coefficients and on $Z$, shared by the two systems.

If the two decoded functions $A$ differ, their difference has degree at most nine along at least $3/4$ of the directions. Thus their values on the first block differ with probability at least $1-18/q$. Otherwise the two functions $G$ must differ, since a common $G$ would make $D$ identically zero. Their vector difference has the same degree guarantee on the triple space, so they differ at a fraction at least $1-18/q$ of triples. For each of these triples precisely $1/q$ of the vectors $v$ annihilate that nonzero difference. Accounting for the decoding error in the single coordinate used on each side, the relative distance in either case is at least
$$
(1-18/q)(1-1/q)-2\cdot2^{-17}>0.999984.
$$

This also rules out a simple explanation in terms of swapped gate labels. Start with a single satisfying assignment, give $b,c$ their actual constant values in the printed table, and use the same remaining Boolean padding on both sides. Take the same extension by minors $A$. Both completeness proofs work. The first three coordinates then agree exactly everywhere. The separation is forced entirely into the fourth coordinate, which encodes a different certificate. In this example the two exact certificates have no decoding loss, and their encodings differ on at least $(1-18/q)(1-1/q)$ of positions.

**What repairs the transfer?** Each proof separately extends the circuit assignment and computes its own certificate for the resulting identity. See [printed completeness][complete] and [formal completeness][honest]. Merely correcting the unused wire values on the Boolean cube cannot make the same proof perfect in both systems. This is a discrepancy between witnesses, with no failure of the existential theorem.

[Python](compare.py) independently evaluates the two polynomial extensions on the two-dimensional diagonal slice for the circuit with one input, no gates and that input as output. It checks all 24 namings and all choices of the auxiliary name, then verifies the probability arithmetic at the smallest allowed field size. The slice check uses the four-element field for the identities alone. The proof for all allowed fields is by hand. Compare [the log](compare.log) with the output of `python3 -B compare.py`.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L9-L18
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Statements.lean#L28-L41
[companion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/PCP.lean#L22-L43
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Construction.lean#L56-L84
[appendix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/curve.tex#L4-L10
[arith]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L36
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L41-L72
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L35-L71
[identity]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L65-L84
[minors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L53-L60
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/lowdegree.tex#L5-L16
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L34-L53
[decode]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Decoding.lean#L70-L85
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L53-L63
[honest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Identity.lean#L120-L134
[gdecode]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Decoding.lean#L87-L105
[sound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Soundness.lean#L24-L91
