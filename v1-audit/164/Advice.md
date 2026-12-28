# Note 164 · Does the choice of polynomial basis matter on random inputs?

**Yes, even for a computable choice at every length.** For the [five-block product][function] there is a computable sequence of polynomial bases with the following property. Fix any randomized polynomial-time machine and any constant advantage $\delta>0$. At every sufficiently large block length $N$, to succeed with probability at least $1/2+\delta$ on uniform inputs, the machine needs at least

$$
N-\log_2 N-O_{\mathrm{machine},\delta}(1)
$$

bits of advice. Advice means one string chosen for that length, independent of the input and coins. Conversely, $N-\log_2 N+O(1)$ bits suffice for one polynomial-time machine to answer **exactly** for every choice of polynomial bases. The input has $5N$ bits.

This tests the interaction of two [different quantifiers][goals]. The [paper][paper] gets a read lower bound in **any** basis. The proof of membership in P supplies **one** sequence of polynomial bases. The [earlier check](../../resource-counts/Bases.md) separated these by an undecidable choice and a special input at each odd degree. Neither undecidability nor a rare input is needed for the distinction.

## Why the main implication still works

In [the actual construction][uniform], the coefficients of one monic irreducible polynomial of degree $N$ are computed uniformly by [the proved algorithm][shoup]. Choosing a root afterwards fixes a power basis. The first coordinate of the product is just the constant coefficient of a remainder modulo that polynomial. Every root gives the same answer on **all** input strings. The [all-length language][lang] uses the same sequence for its membership and lower-bound proofs, ignoring at most four extra bits at lengths at least five. Arbitrary independent choices of moduli occur only in our test of the stronger interpretation. No uniform lower bound for the cost of the authors' choice follows from this argument.

## Distinct choices have almost uncorrelated answers

Write $Q=2^N$ and encode a block as a binary polynomial of degree less than $N$. For a degree-$N$ monic irreducible $f$ write $F_f$ for the sign $(-1)^{\mathrm{answer}}$ on five independent uniform blocks. If $f\ne g$, then

$$
\big|\mathbb E F_f F_g\big|\le \frac{2+3N/2}{Q}.
$$

First consider the ordinary polynomial product of two blocks **before reduction**. Its law $\mu$ has

$$
\sum_z\mu(z)^2=(1+3N/2)/Q^2.
$$

Indeed, count $ab=cd$. The zero product contributes $(2Q-1)^2$. Otherwise write $a=hu$, $c=hv$ with $u,v$ coprime. Then $b=wv$, $d=wu$. For $r=\max(\deg u,\deg v)$ there are $(2^{N-r}-1)^2$ choices of $h,w$. The number of ordered coprime pairs of nonzero polynomials of maximum degree $r$ is one at $r=0$ and $3\cdot 4^r/2$ at $r>0$. To see this, let $P_r=(2^{r+1}-1)^2-(2^r-1)^2$ count all pairs of maximum degree $r$. Subtract $2P_{r-1}$ for $r>0$, by grouping pairs by the degree of their monic gcd, with $2^j$ gcd choices of degree $j$. Thus the total count is

$$
(2Q-1)^2+(Q-1)^2+\frac32\sum_{r=1}^{N-1}4^r(2^{N-r}-1)^2
=(1+3N/2)Q^2.
$$

Divide by $Q^4$. Passing to the pair of residues modulo $f,g$ preserves this count. Equal residues would make the difference divisible by $fg$, whose degree exceeds that of any product.

Fix a nonzero fifth block. It is nonzero in both fields. Group blocks one and two into a product $x$ and blocks three and four into a product $y$, both viewed as residue pairs. The product of the two signs is $(-1)^{B(x,y)}$ for a bilinear pairing on the $Q^2$ residue pairs. Each summand of $B$ takes the constant coefficient after multiplying in one field by the fifth block. The pairing is nondegenerate. For any nonzero $x$, choose $y$ supported on a nonzero component of $x$ to make that component's product with the fifth block equal to one.

The sign matrix has orthogonal rows of length $Q$, since every nontrivial binary linear form is balanced. Its operator norm is $Q$. Cauchy–Schwarz bounds the conditional correlation by $Q\sum_z\mu(z)^2$. Allow an additional $1/Q$ for a zero fifth block. This proves the claim.

## A computable sequence that requires nearly the entire choice

Let $M$ count the monic irreducibles of degree $N$. The full-degree elements in the field of order $Q$ occur in Frobenius orbits of size $N$. Lower-degree elements lie in subfields of degrees at most $N/2$, giving

$$
Q-2^{\lfloor N/2\rfloor+1}\le NM\le Q.
$$

Regard functions as vectors with the uniform inner product. For one machine and one advice string let $G$ be its expected output sign given each input. Its norm is at most one. If $a$ moduli give correlation at least $\eta>0$ with $G$, and the pair bound is $\alpha\le\eta^2/2$, then

$$
a^2\eta^2\le\left\|\sum F_f\right\|^2\le a+a^2\alpha,\qquad a\le2/\eta^2.
$$

The sum is over those $a$ moduli. [Lean checks this implication](Pack.lean).

Enumerate machines using fair random bits, each at infinitely many positive indices. At length $N$, simulate the first $N$ machines with an $N^N$ step cutoff and a fixed answer on timeout. At index $i$ exclude every modulus for which any advice string of length at most

$$
\lfloor\log_2 M\rfloor-6-4\lceil\log_2 i\rceil
$$

gives correlation at least $1/i$. A negative limit allows no strings. This is a finite calculation by enumerating inputs and random tapes up to the cutoff. For all sufficiently large $N$, $\alpha\le1/(2N^2)$. Consequently the total excluded fraction is at most

$$
\sum_{i=1}^{N} 2i^2\,2^{1-6-4\lceil\log_2 i\rceil}\le\frac1{16}\sum_{i=1}^\infty i^{-2}<1.
$$

Choose the first unexcluded modulus, with an arbitrary fallback at small sizes if necessary. The selection is computable, with no claim of efficiency. For a fixed machine choose one occurrence $i$ with $1/i\le2\delta$. Its polynomial running time on the relevant strings eventually fits the cutoff. Success $1/2+\delta$ gives correlation $2\delta$, so the advice length must exceed that index's limit. The estimate on $M$ gives the claimed lower bound.

## Is a short index actually usable in polynomial time?

Just counting moduli does not answer this. Here is a way to decode an index in polynomial time, including when $N$ is even. Treat degree one separately, where the answer is the product of the bits. For $N>1$ build one reference field by [the same uniform algorithm][shoup].

**Obtain coordinates in which squaring rotates the bits.** The squaring operator $D$ has minimal polynomial $X^N-1$. It satisfies that polynomial, and a shorter relation would give a nonzero polynomial $\sum_{j<N} c_j Z^{2^j}$ vanishing at every field element despite having degree less than $Q$. The monic annihilator of each coordinate vector is found by linear dependence among its iterates. Their least common multiple is the operator's minimal polynomial.

Combine two vectors with annihilators $p,q$ into one with annihilator $\mathrm{lcm}(p,q)$. Put $z=(q/\gcd(p,q))^N$, $h=\gcd(p,z)$ and $b=\gcd(q,z)$. Apply $h(D)$ to the first vector and $(q/b)(D)$ to the second. Their annihilators are $p/h$ and $b$. These are coprime and their product takes the larger multiplicity of every factor, since $z$ selects precisely the factors more frequent in $q$. The sum has this product as annihilator, as the two cyclic subspaces intersect trivially. Iterate to find a vector with $N$ independent iterates. Those iterates give the desired basis.

**Index the orbits without listing them.** The length-$N$ binary strings of least rotation period $N$, modulo cyclic shift, now correspond exactly to the $M$ minimal polynomials. Represent each class by its least rotation in lexicographic order. To count representatives at least a given word $w$, forbid every pattern consisting of the first $j$ bits of $w$ followed by zero where bit $j$ of $w$ is one, indexing from zero. Avoiding these patterns in the periodic repetition means every rotation is at least $w$.

Use $N$ states, the proper prefixes of $w$ including the empty prefix. On each bit, discard the step if a forbidden suffix appears, otherwise keep the longest suffix that is a proper prefix. This suffices because all other candidate prefixes are suffixes of that state. Let $A$ count allowed labeled transitions between states. For each $d\mid N$, $\mathrm{tr}(A^d)$ counts the length-$d$ words whose periodic repetition is allowed. Each such word has a unique compatible closed path with specified starting time. The preceding $N$ bits determine the state, even for $d<N$ by repetition. Subtract counts of smaller least periods in divisor order, and divide the least-period-$N$ count by $N$.

Binary search using these counts retrieves a representative from $\lceil\log_2 M\rceil$ advice bits. The matrix entries and counts need only $O(N)$ bits. Read that representative in the rotating basis and find the first dependence among the ordinary powers of the resulting element. This gives the requested modulus. Use the original five input blocks as coefficients in its **power basis**, then multiply and reduce as in the paper. All steps take polynomial time.

## Reproduction and limits

Run **python3 -B basis.py** and compare [the log](basis.log). [The script](basis.py) counts product collisions through degree nine and computes every pair correlation through degree six, checking degree three also by direct evaluation of all five blocks. It checks every threshold and every modulus through degree nine and three index choices per degree through sixteen. Small reference fields use exhaustive search. The asymptotic construction uses the cited polynomial-time field construction.

With the pinned Mathlib dependencies on the Lean search path, run the following and compare [the axiom report](Pack.log).

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Pack.lean

Only the bound on the number of correlated vectors was checked in Lean. The remaining proofs are by hand. This check does not rebuild the upstream construction.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/tex/intro.tex#L19-L29
[goals]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Statements.lean#L18-L58
[function]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean#L64-L81
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/InP.lean#L17-L42
[shoup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Shoup.lean#L85-L91
[lang]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Language.lean#L76-L125
