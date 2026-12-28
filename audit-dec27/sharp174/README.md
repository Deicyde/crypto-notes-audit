# Note 174 · How long is the shortest proof at the stated threshold?

**The linear estimate is an upper bound.** [Section 1][intro] gives a polynomial upper bound at $m=n^{k-1}$. [Lean's statement][goal] asks for a tree-like refutation of at most $C n$ lines and [its proof][last] explicitly says $O(n)$. The estimate holds. Interpreting “linear” as the order of the minimum would give a false conclusion.

Here is a sharper comparison in the same sample and proof systems. For fixed $k\ge3$, write $d=k-2$. Use natural logarithms below. Suppose

$$
\rho=\frac{n^{k-1}}m=(\log n)^{\beta+o(1)},\qquad -\infty<\beta<d.
$$

With probability tending to one, the minimum numbers of lines in **tree-like resolution, unrestricted resolution and resolution over parities** are all

$$
\left(\frac{2}{d-\beta}+o(1)\right)\frac{\log n}{\log\log n}.
$$

In particular at $k=3,m=n^2$ the leading factor is two. At $k=3,m=\lfloor n^2/\sqrt{\log n}\rfloor$ it is four. The latter sequence satisfies the hypotheses of [Theorem 1.1][title] even though the displayed real lower bound there tends to one. The [earlier weak-bound example](../../v1-audit/174/README.md) with $m=\lfloor n^2/\log_2 n\rfloor$ lies exactly at the excluded endpoint $\beta=d=1$. This argument leaves that case open.

This is an audit deduction about the size of the shortest proof. It makes no claim about efficiently finding one or about the range $m=n^{2-\varepsilon}$ for fixed $\varepsilon>0$. The asymptotic probability argument is written below. The Lean files check the deterministic proof construction and the overlap condition.

## Inputs and the lower bound

The [sample][sample] makes $m$ independent draws, with repetitions. Disregarding order, each signed clause has probability $1/N$, where $N=2^k\binom nk$. All $k!$ orders give the same [inclusions][rules] and equivalent parity axioms. The [size definitions][size] count input lines too.

A parity refutation of length $s$ uses an unsatisfiable subfamily of at most $(s+1)/2$ clauses. See [the extraction check](../cores174/Floor.lean) or take the ancestors of the empty line. With $a$ input nodes and $b$ binary inferences the connected graph needs $a+b-1\le2b$. Soundness makes those inputs unsatisfiable. Delete duplicates and select one actual sample position for each distinct input clause. This preserves unsatisfiability and can only decrease the count. A matching of clauses to distinct variables would satisfy them, so Hall's theorem gives some $j\le(s+1)/2$ sample positions using at most $j-1$ names. This also applies to ordinary proofs by [conversion][convert].

A union bound gives

$$
\binom mj\binom n{j-1}\left(\frac{j-1}{n}\right)^{kj}
\le \frac{j}{n}\left[\frac{e^2j^d}{\rho}\right]^j.
$$

For $j$ up to $(1-\varepsilon)\log n/((d-\beta)\log\log n)$, $0<\varepsilon<1$, the bracket is at most $(\log n)^{d-\beta+o(1)}$. The sum is $n^{-\varepsilon+o(1)}$ or smaller. This gives the claimed lower bound, with the factor of two.

## The upper bound

Use three independent batches, each having a Poisson number of draws of mean $m/4$. Together they have at most $m$ draws with probability tending to one. Couple them by cutting an independent stream at these random lengths. A successful tree proof persists when more clauses are added. Within each batch, the indicators of presence of distinct signed clauses are independent, each with probability

$$
p=1-e^{-m/(4N)}=\Theta_k(1/(n\rho)).
$$

Choose constants $\max(0,\beta/d)<\gamma'<\gamma<1$. Set $h=\lceil(\log n)^\gamma\rceil$ and $r=\lfloor\log n/(\log\log n)^2\rfloor$. Thus $h=o(r)$ and both are negligible compared to the asserted proof length.

### Batch one supplies many disjoint proofs of single literals

Start with a full binary decision tree of depth $k-1$ using a different name at each internal node. Each leaf gives the clause of its path's false literals. Add the same fresh positive literal $x$ to every clause. This yields $j_0=2^{k-1}$ clauses on $j_0$ names and a tree proof of $x$. Select the all-positive leaf and write its clause $R\vee a\vee b$, where $R$ consists of $d$ names and includes $x$.

Replace this leaf by a chain with $h$ new names. Its first clause is $R\vee a\vee z_1$. For $2\le i\le h$ use

$$
\neg z_{i-1}\vee z_i\vee\bigvee D_i,
\qquad D_i\subseteq R\cup\{a,\neg z_1,\ldots,\neg z_{i-2}\},\qquad |D_i|=d.
$$

End with $R\vee\neg z_h\vee b$. All clauses have $k$ distinct names. Under falsification of the original leaf each step forces the next bit, until the final contradiction. Resolving backwards derives the old leaf using each replacement clause once. The other leaves still work unchanged. Equivalently the chain successively splits the current last clause. At step $i$ the two replacement clauses carry the old last clause between them, and both mention at least one old name. There are $j=j_0+h$ clauses on $j$ names.

**Overlap condition.** Every nonempty proper subfamily of $q$ clauses uses at least $q+1$ names. Before adding $x$, a proper collection of paths visits at least as many internal names as leaves. Its union has $q-1$ binary branch nodes and at least one unary node. Adding $x$ gives the extra name. To extend the chain one step, replace the current last clause by two with a fresh common name. Together they contain every name from the old clause. If a proposed subfamily contains both, contract them and use the old bound plus the fresh name. If it contains just one, the other selected clauses were a proper subfamily and the new name is additional. A singleton already has $k$ names. If it contains neither, the old bound applies. This proves the condition for every $h$.

**Counting distinct families.** For each injection of the $j$ names the number of filler choices is
$\prod_{i=2}^h\binom{d+i-1}{d}$. Its logarithm is $d h\log h+O_k(h)$. The multiplicity of a family is at most $j^{j_0}$. Indeed, specify which names occupy the original $j_0$ roles. Among the remaining names each $z_i$ occurs positively in exactly one clause. Draw an arrow to it from each negative connector in that clause. All arrows point forwards and all consecutive arrows occur, forcing a unique order. This recovers the fillers too.

Consequently the expected count $M$ of distinct families present is at least

$$
\frac{(n)_j p^j}{j^{j_0}}\prod_{i=2}^h\binom{d+i-1}{d}
=\exp\big((d\gamma-\beta+o(1))h\log\log n\big),
$$

where $(n)_j$ is a falling factorial. Distinct families sharing $q\ge1$ clauses share at least $q+1$ names. With no shared clause, a pair that shares a name still shares at least $q+1$. In either case the expected count of such ordered pairs is at most

$$
\sum_{q=0}^{j-1}\exp(O_k(j\log j))\ n^{2j-q-1}p^{2j-q}=n^{-1+o(1)}.
$$

The exponential factor allows all filler choices and identifications among $2j$ roles. It is $n^{o(1)}$ because $\gamma<1$. Disjoint families have independent presence indicators. Thus the variance is at most $M+o(1)$ and with high probability the present families are mutually disjoint and supply at least $(k-1)\lceil e^h\rceil$ unit proofs.

### Batch two grows a small set of true names

Try at most $\lceil e^h\rceil$ groups of $k-1$ unit proofs. Reserve all the selected families' variables. Within a trial, when $s$ variables are known true, test clauses with $k-1$ negative antecedents from them, including the most recently added name, and one positive consequent on a fresh unreserved name. Initially designate any one name as most recent. On success choose one consequent, add it to the true set and repeat until size $r$. On failure abandon this trial. Names added in any trial are never used again in a later trial.

We call the presence indicator for one signed clause its bin. At each step all tested bins are fresh, even conditional on the past. The negative set contains a name new to the list of antecedents, and a different trial uses disjoint antecedents. There are always $n-o(n)$ possible consequents, since $e^h(j+r)=n^{o(1)}$. Thus failure at this step has probability at most $\exp(-c s^d/\rho)$ for a fixed $c>0$, using $\binom{s-1}{d}$ choices of antecedents.

Through $s_0=\lceil(\log n)^{\gamma'}\rceil$ every step succeeds with probability at least $c'\min(1,1/\rho)$ for a fixed $c'>0$. Multiplying conditional bounds costs at most $O(s_0\log\log n)=o(h)$ in the negative logarithm. Beyond $s_0$ the sum of all remaining failure probabilities is at most $r\exp(-c s_0^d/\rho)=o(1)$. A trial succeeds with conditional probability at least $\exp(-o(h))$. The chance every trial fails tends to zero. Only the successful trial enters the proof.

### Batch three finishes with a short path

Keep the most recent true name $u$ as the starting vertex. The other $r-1$ true names form a pool. Exclude all reserved and previously used names except $u$ and the pool. On the unused names together with $u$, draw an arc $v\to w$ for distinct vertices when a clause $\neg v\vee w$ with $d$ additional negative pool literals is present. Distinct arcs test disjoint bins. Arc probability is

$$
1-(1-p)^{\binom{r-1}{d}}=\Theta_k(r^d/(n\rho)).
$$

Write $A=r^d/\rho=(\log n)^{d-\beta+o(1)}$. Starting at $u$, expose arcs only from a fresh frontier to vertices never retained. For a sufficiently small fixed $c_0>0$ take $a=\lfloor c_0 A\rfloor$. From a frontier of size $f$, keep exactly $\min(af,\lfloor n/8\rfloor)$ fresh targets, leaving surplus hits eligible as targets at the next step. Only incoming arcs to those surplus targets have been tested. No bin with a tail in the next frontier has been exposed. Stop upon attaining the cap. Prior to a step the total kept is at most twice the current frontier for large $n$, so at least $n/2$ potential targets remain.

Here is a quantitative check on that growth rule. For a lower arc probability $c_1 A/n$, the mean number of reached targets is at least $\tfrac n2(1-e^{-c_1 A f/n})$. If $c_1 A f/n\le1$, this is at least $c_1 A f/4$. Otherwise it exceeds $n/4$. Taking $c_0\le c_1/8$ makes the mean at least twice the requested number. A binomial lower-tail bound makes the sum of failure probabilities $o(1)$ over $O(\log n)$ steps, since $a=(\log n)^{d-\beta+o(1)}$.

At the cap, test the all-negative clauses on $u$, one frontier vertex and $d$ pool names. They are independent of the arc tests. Failure has probability at most $\exp(-\Omega(A))$. Any hit contradicts the true starting bit along a path of length at most

$$
\left\lceil\frac{\log n}{\log a}\right\rceil
=\left(\frac{1}{d-\beta}+o(1)\right)\frac{\log n}{\log\log n}.
$$

The tree uses $(k-1)j$ seed leaves, $r-(k-1)$ growth leaves, one leaf per path arc and a terminal negative clause. It resolves backwards, carrying earlier false literals in the conclusion so that **no unit proof is copied**. The [tree constructor][tree] permits this through weakening in the two premise inclusions. With $b$ leaves the size is $2b-1$. The seed and growth terms are lower order, giving the matching leading constant.

## Replay and limits

Run `sh replay.sh /path/to/crypto-notes` here with Git, Elan, Lean 4.34.1 and Python 3.10+. The [runner](replay.sh) checks the revision and relevant tracked files, builds the pinned definitions using [extract.py](extract.py), and compares [19 axiom reports](expected.log) and [the finite log](expected-python.log).

* [Proof.lean](Proof.lean) assembles the actual tree and derivation, including either sign of a forced step, patching leaves, obtaining unit proofs and resolving the final chain in the stated line count. [Example.lean](Example.lean) realizes two patched seed trees and four more input clauses on 15 names. It checks proper width three and constructs a 31-line refutation over those natural-number names. They can be relabeled into any set of at least 15 variables.
* [Support.lean](Support.lean) checks the overlap invariant starting at one leaf, attaching disjointly labelled subtrees, adding the common name and repeatedly splitting one clause. It counts contained clauses against the selected entries in the list of variable names. In the construction the list has distinct entries. If the names of a proper subfamily already contain every clause support, the total number of names equals the full family size and still exceeds the subfamily size.
* [check.py](check.py) reconstructs the order of connectors and checks 2,761,008 nonempty proper subfamilies across 1,080 labelled examples at widths three through five. All 32,768 assignments to the concrete example are tested. Each input has a witness falsifying it alone, so the lower bound also gives optimality for that example.

The tree and inference definitions are copied from the pin. The upstream Mathlib project is not rebuilt here. The probability estimates, counts of large templates, correspondence between a successful trial and the input hypotheses of the Lean construction, and limiting comparison are mathematical arguments above. The finite tests do not estimate an asymptotic constant.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/tex/intro.tex#L11-L23
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L57-L65
[last]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/UpperBound.lean#L71-L81
[title]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Statements.lean#L37-L51
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/RandomCNF.lean#L12-L24
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Resolution.lean#L11-L19
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Definitions.lean#L17-L33
[convert]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/ParityResolution/Basic.lean#L46-L55
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/Definitions.lean#L35-L44
