# Note 220 · One spare can be the purifier

**The non-derivability claim in [Theorem 1.1][paper] holds.** Its 28-system inequality also gives an explicit separation on **27 arbitrary mixed systems**. On basic tables normalized to total entropy one, the resulting form has exact minimum $-1/2$. On the slice of total entropy zero, the basic inequalities already imply this reduced form. That explains why simply repeating the purification step stops here.

These are deductions from the pinned theorem. The [paper][cone] and [Lean][statements] state the cone corollary for $n\ge28$. The paper also mentions separate work on fewer systems. This check makes no priority claim.

## The reduced inequality

Write $a,b,c,d$ for the originals. Reserve $e=a_2$ as the purifier and let $N$ be the remaining 27 systems. For an entropy table $S$ on $N$, make the complementary extension

$$
H(X)=\begin{cases}S(X)&e\notin X,\\ S((N\cup\{e\})\setminus X)&e\in X.\end{cases}
$$

Let $A=\{a_1,a_3,a_4,a_5,a_6\}$ and let $\Delta_N$ use the [ordered conditional-entropy sum][defs] within the remaining families of sizes $5,6,8,8$. Define

$$
L_C(S)=\mathrm{ZY}_S(a,b,c,d)+C\left(\Delta_N+\sum_{i\in A}
\big[2S(N\setminus\{i\})-S(N)-S(\{i\})\big]\right).
$$

The parentheses are exactly $\Delta(H)$. The 162 retained summands and both directions of the five pairs involving $e$ account for all 172 terms. In particular, deleting the spare without its ten contributions would give a different form.

**Validity for states.** Purify any mixed state on $N$, grouping the entire purifying register into the one finite-dimensional system $e$. The [upstream construction][purify] uses a doubled basis, which can be grouped in this way because [local dimensions are arbitrary][state]. The two sides of every pure bipartition have the same nonzero marginal eigenvalues by Schmidt decomposition. Their entropies therefore agree, giving exactly $H$. Apply the [proved inequality][proved] to get $L_{100000}(S)\ge0$. No input systems are assumed to be copies or independent.

## A separating table that already has pure-state symmetry

Let $r(X)$ be the [paper's Vámos value][vamos] on the distinct labels represented in $X$. On the 28 names put

$$
P(X)=r(X)+r(X^c)-4.
$$

The rank function on label images is submodular by monotonicity and submodularity on labels. Its complement is also submodular since complementation exchanges unions with intersections. Also $P(\emptyset)=P(N\cup\{e\})=0$ and $P(X)=P(X^c)$. Here “pure” for a table means exactly this complement symmetry. It does not assert that a state realizes the table.

For clarity, the [basic inequalities][basic] on disjoint systems are equivalent to normalization at the empty set and the two tests

$$
h(X)+h(Y)\ge h(X\cup Y)+h(X\cap Y),\qquad
h(X)+h(Y)\ge h(X\setminus Y)+h(Y\setminus X).
$$

For the first test take the disjoint parts $X\setminus Y,Y\setminus X$ conditioned on their intersection. For the second take the intersection conditioned separately on those two differences. Conversely choose $X,Y$ to be the two unions containing the shared part of a disjoint triple. A symmetric submodular table passes the second test by applying the first to $X^c,Y$. Thus $P$ is basic.

Every subset used by the original form leaves at least one representative of each label in its complement. Consequently $P$ agrees with $r$ on those coordinates, giving $\Delta(P)=0$ and $\mathrm{ZY}_P=-1$ exactly as in the [upstream independent witness][independent]. Restricting $P$ to $N$ preserves the basic inequalities. Its complementary extension is $P$ itself. Since $P(N)=P(\{e\})=2$, the restricted table divided by two has total entropy one, every singleton entropy one and $L_C=-1/2$ for every $C$.

This excludes a derivation from the basic inequalities even after adjoining a purifier and using complement identities. In general, the complementary extension of a basic table is again basic. To check submodularity, when both sets omit the purifier use submodularity on $N$. When both contain it take their complements. In the mixed case the required inequality is precisely the second test above on the two subsets of $N$ used to evaluate their entropies. Adding independent systems by summing two tables on disjoint factors also preserves both tests. These observations concern these specific auxiliary operations. They give no extension with additional matching marginals or conditional independence constraints of a [copy lemma][copy].

The inequality is continuous and linear, so it holds on the closure of entropy vectors. The extra-system argument of [Corollary 1.2][closure] now works for every $n\ge27$ by ignoring further systems and extending the separating table by zero-entropy parties.

## Why the normalized gap cannot be larger

For every basic $S$ on $N$ and every $C\ge1/2$ we have

$$
2L_C(S)+S(N)\ge0.
$$

Only $C=100000$ is needed for the quantum conclusion here. The range $C\ge1/2$ refers to the displayed bound on basic tables.

Work on its extension $H$ and write $y=H(a\mid bcd)$, $t=H(a\mid e)$, $s=H(e\mid a)$. Expanding the [definition of ZY][basic] gives

$$
\begin{aligned}
2\mathrm{ZY}+H(a)&=y+K,\\
K&=I(a;b)+I(a;b\mid c)+I(a;b\mid d)\\
&\quad+3I(a;c\mid d)+3I(a;d\mid c)+2I(c;d\mid a)\\
&\quad+I(c;d\mid b)+I(c;d\mid ab)\ge0.
\end{aligned}
$$

In the row of $\Delta$ with first argument $a$, set aside $t$. Pair $y$ with one of the four remaining terms by weak monotonicity. The last three have nonnegative sum because every pair does. So that row is at least $t-y$. In the row for $e$, add a second copy of $s$. Pair each copy with a different remaining term, then pair the two left over. That row is at least $-s$. All other rows are nonnegative by [the same pair argument][penalty]. Since $H(e)-H(a)=s-t$,

$$
2L_C(S)+S(N)=K+(\Delta-t+y+s)+(2C-1)\Delta\ge0.
$$

The witness attains equality. For $C>1/2$, equality forces $\Delta=0$. Then every directed term is zero since each is at most $\Delta$, so equality is equivalent to $\Delta=0$, $y=0$ and all eight terms of $K$ vanishing.

In particular $L_C$ is already nonnegative on every basic table with $S(N)=0$, including all complement-symmetric tables on $N$. Applying the same construction once more to this particular reduced inequality therefore yields no separation on 26 systems. This is a limit of that procedure only.

## Verification and scope

* [Purity.lean](Purity.lean) proves the generic complement and extension rules with integer-valued tables on Boolean masks. [Labels.lean](Labels.lean) checks the four-label rank function and proves the symmetrized witness is basic for every label map.
* [Sharp.lean](Sharp.lean) checks the linear identities, the two special rows, cycles for the other rows and equality arithmetic over integers.
* [check.py](check.py) expands the precise 28-system forms as sparse integer coefficient vectors with the empty coordinate fixed to zero. It checks every directed summand, every disjointness condition and each individual row after eliminating $e$. The certificate for $4\mathrm{ZY}+2H(e)+2\Delta$ reduces to 16 strong-subadditivity and 161 weak-monotonicity rows. The one for $2\Delta$ reduces to 10 and 162. Adding $199999$ copies of the latter gives exactly $4L_{100000}+2S(N)$. These are identities of coefficients and so apply to real tables. Every certificate row is tight at the witness.

The proofs connecting masks to disjoint triples, pure states to complementary tables, and the finite-dimensional cone argument are written above. These standalone checks do not rebuild the original Mathlib proof, and they do not settle the four-system question or optimize the quantum penalty coefficient.

With Lean 4.34.1 through Elan and Python 3.10 or later, run in this directory.

~~~sh
sh replay.sh > replay.log
cmp replay.log expected.log
~~~

The replay checks [27 axiom reports](expected.log) and [the sparse certificate](expected-python.log) and rejects proof placeholders and warnings.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L9-L38
[cone]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L40-L46
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Statements.lean#L18-L36
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L54-L91
[purify]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Systems/Entropy.lean#L105-L115
[state]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L16-L26
[proved]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L53-L68
[vamos]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L7-L26
[basic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L32-L50
[independent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L49-L77
[copy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Statements.lean#L43-L62
[closure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Cones.lean#L28-L60
[penalty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L28-L43
