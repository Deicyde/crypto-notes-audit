# Note 168 · When a polynomial number of outmap queries suffices

**Every fixed family of $M\ge1$ unique sink orientations supplied in advance admits a deterministic sink finder with at most $\lfloor\log_2 M\rfloor$ vertex queries.** A query reveals the entire set of outgoing directions at the chosen vertex. The family may be specified in advance by a promise. The actual member is hidden.

For generic linear objectives on deformed $d$-cubes and for nondegenerate P-matrix orientations this gives **$O(d^3)$ queries**. The work between queries can be enormous. The result places no polynomial time bound on that work.

[Finding 79](../../note-168/README.md) exhibited a geometric obstruction on typical inputs of the paper's distribution. This check rules out a superpolynomial outmap query lower bound on **any** distribution on either of the two geometric classes above. [Theorem 1.1 and the pivot remark][intro] remain correct. The paper [expressly limits its results to abstract cubes][scope]. This is a consequence of comparing promises, with no new defect attributed to the authors.

## Why the family can be halved

An outmap $s$ is a permutation when we identify subsets of the $d$ directions with $d$-bit vertices. Its sink is the preimage of the all-zero answer. The permutation fact is classical. [Szabó and Welzl, §2, Lemmas 2.1–2.2][sw] show that reversing one coordinate direction throughout a cube preserves the unique sink property. In each face containing that direction, the two opposite facets keep their own sinks and the reversal exchanges which of them is the face sink. Reverse every direction in a shared outmap answer and two vertices giving that answer would both be sinks. They must coincide. [Cube.lean](Cube.lean#L66-L159) checks this reasoning for arbitrary finite dimensions, without assuming acyclicity.

Keep the candidates consistent with the answers received. Stop when one candidate remains. Otherwise use the following variant of the [standard halving method][learn].

1. If some vertex has no strict majority answer, query it. Every possible answer retains at most half of the candidates.
2. Otherwise every vertex has a strict majority answer. Two such majorities share a candidate. As that candidate is a permutation, different vertices have different majority answers. The majority map is therefore itself a permutation. Query the vertex with majority answer zero. A zero answer solves the problem immediately. Any other answer retains fewer than half of the candidates.

A majority here is for a **whole vector**, never a coordinate-by-coordinate vote. The majority map need not belong to the family. [Search.lean](Search.lean#L38-L120) proves a single selection lemma covering both cases and constructs a bounded decision tree. For any target, a list of fewer than $2^{q+1}$ permutations needs at most $q$ queries. This follows by induction since every nonterminal bucket has size below $2^q$. The bound covers the branches where the oracle is inconsistent with all candidates, which matters for the [all-input budget][budget].

## Which geometric promises this settles

[Foniok, Gärtner, Klaus and Sprecher, Theorem 3.3][count] bound the number of labeled $d$-dimensional P-matrix orientations by

$$
(4e\,2^d)^{d^2+d}.
$$

Their count allows arbitrary real coefficients. It uses the signs of $d2^d$ polynomials in $d^2+d$ parameters. Their [class inclusions in §2][lp] put generic linear-objective orientations of combinatorial cubes inside the acyclic P-matrix class. Replacing maximization by minimization negates the objective. The logarithm of the displayed bound is at most $(d^2+d)(d+\log_2(4e))$. Some P-matrix orientations have cycles, which cause no problem for the search argument. Restricting to acyclic ones only shrinks the family.

The [paper's reductions][applications] go from applications to abstract cube search. An attempted reduction in the other direction would face a quantitative barrier. Suppose it gives access to a promised $d$-dimensional geometric outmap, spending at most $b$ source queries per simulated vertex query, with at most $a$ other source queries for setup and decoding. Suppose decoding the geometric sink solves the original task. Composing with the decision tree costs at most

$$
a+b(d^2+d)(d+\log_2(4e))
$$

source queries. This contradicts [Theorem 1.1][intro] if $a,b,d$ are polynomial in source dimension $n$ and the composed success on the hard law is greater than $1/n$ for sufficiently large $n$. The argument also covers a randomized classical reduction with these worst-case budgets. It presumes that the simulation uses only the permitted source oracle. Explicit input data, richer queries and arbitrary reductions between computational problems are outside this comparison.

Padding by independent directions in the [paper's proof][pad] keeps any violating face by fixing the padding bits. In the other direction, a promised geometric orientation with additional objective values still allows the tree to ignore those values and use the outmap. Neither observation settles the [open question about the full Holt–Klee class][closing]. That condition alone does not supply the above counting bound.

## What counts as a pivot

[Lean's pivot theorem][pivot] assumes correctness on **every acyclic unique sink orientation**. Its steps are rounds of queries, with no requirement to follow an edge. The [adaptive version][adaptive] bounds the total number of queries by the assigned step count times a polynomial. It also requires correctness on the entire input class.

Even an edge-following rule can benefit from the geometric promise **if arbitrary off-path queries are allowed**. First find the sink $z$ by the tree. At a current vertex $v\ne z$, take the face freeing exactly the coordinates where $v$ and $z$ differ. Its sink is $z$. Query $v$ and take any outgoing direction in that face. This decreases Hamming distance by one. [Consequences.lean](Consequences.lean#L11-L68) proves a directed route of at most $d$ edges from any start. The tree queries can be charged as separate one-query rounds or allowed as adaptive inspections before moving. Count a terminal inspection as a step even when the initial vertex is already the sink. This keeps the query budget valid on zero-edge paths. This argument gives no bound for rules restricted to inspecting vertices actually visited.

One can even require correctness on the entire abstract class and retain the fast behavior on the promised subclass. Check whether the proposed sink really has empty outmap. If it does not, enumerate vertices until finding the sink. The cost outside the promise can then be exponential, as the original lower bound permits.

## A consequence for the paper's hard samples

Let $\mu$ be a law satisfying the [explicit bound][explicit] with $\varepsilon=(L+1)n\exp(-h/4)$ and let $q<P^L$ be a nonnegative integer. For **any fixed collection** $\mathcal C$ of fewer than $2^{q+1}$ outmaps of unique sink orientations,

$$
\Pr_\mu[s\in\mathcal C]\ \le\ (q+1)\varepsilon.
$$

Run the tree for $\mathcal C$ one query per round, so its [worst-case budgets][budget] are both at most $q$. It succeeds on every member and meets the query and round bounds everywhere. [The Lean check](Consequences.lean#L70-L78) proves the inclusion argument for any downward-closed smallness condition. Taking that condition to be the stated probability bound gives the inequality. It applies as well to the orientation induced by a [hard completely unimodal objective][values]. A global minimum is a sink of the whole cube and that sink is unique. Queries may ignore the objective.

For example, a fixed decoder with descriptions of at most $q$ bits has fewer than $2^{q+1}$ descriptions. Keep just its valid outmaps. This applies to arbitrary encodings, including circuits over a fixed finite Boolean gate set with bounded fan-in. A circuit of size $S$ with $n$ inputs and outputs can be written using $O((S+n)\log_2(S+n+2))$ bits by listing gates in dependency order, their wire indices and the output wires.

In the [paper's sequential schedule][schedule] take $q=P^L-1$. Then $q=2^{(1/16-o(1))\log_2^2 n}$, and $q$ is below the large query budget used to choose $h$. Thus $(q+1)\varepsilon\le (L+1)/n^2$. For every fixed $0<\eta<1/16$, the probability that the sampled outmap has a circuit of size at most $2^{(1/16-\eta)\log_2^2 n}$ tends to zero. The circuits here compute **all outmap answers**. The sink alone always takes just $n$ bits to write down. The claim concerns random samples from this law and supplies no explicit circuit lower bound for one uniformly specified function.

## Sharpness on a single deformed cube

[Borzechowski and Weber, Theorems 23–24][bw] already give a linear deterministic lower bound by maintaining a shrinking subcube in the P-matroid and P-matrix settings. Here is a direct sharpness test for the logarithmic family bound. It uses $2^d$ fixed objective choices on one polytope. Only outmaps are revealed. We make no priority claim for the halving argument or this example.

For a hidden $s\in\{0,1\}^d$, orient direction $i$ toward $s_i$ when the earlier bits of the query $v$ agree with $s$, and toward zero otherwise. The unique sink is $s$. A query reveals exactly the first mismatching index, or that there is none. Earlier outmap bits are zero, the first mismatch gives one, and later bits equal the corresponding query bits.

Maintain a fixed prefix of $s$. If a query already disagrees there, its answer is determined. Otherwise fix the next secret bit opposite to that query bit. The entire answer is now fixed. Fewer than $d$ queries leave two possible sinks. [Sharp.lean](Sharp.lean#L33-L135) proves the face promise, the sink identity and the worst-case lower bound for every deterministic tree. The upper bound therefore holds with equality for this family, even if the algorithm knows the polytope.

To see the linear realization, number coordinates from zero. Use

$$
0\le x_j\le 1+2\sum_{i>j}x_i,
\qquad
\text{maximize }\sum_i c_i x_i,
\qquad
c_i=2s_i-1-2\sum_{j<i}s_j .
$$

Each interval has strictly positive width. Successively choosing endpoints from the last coordinate to the first gives vertices labeled by their lower or upper choices $v_j$. The active rows are triangular and independent. No two endpoints of one interval can be tight together, and every consistent partial choice is realized with the other inequalities strict by choosing interior points in the remaining intervals. Thus this is a bounded combinatorial cube.

Along edge $i$, the later coordinates are fixed. Substitute earlier active equations in increasing index order, using $x_j=v_j(1+2\sum_{\ell>j}x_\ell)$. The coefficient of $x_i$ becomes

$$
g_i=c_i+2\sum_{j<i} v_j g_j
    =2s_i-1-2D_i,\qquad
D_i=\sum_{j<i}(s_j-v_jg_j).
$$

Starting at $D_0=0$, the recurrence is $D_{i+1}=(1+2v_i)D_i+[s_i\ne v_i]$. Hence $D_i=0$ precisely before any earlier mismatch. The coefficient is positive exactly when the prescribed direction points toward one, and is never zero.

To break possible ties between nonneighbors, add $\sum_i x_i B^{-i-1}$ to the objective with $B=3^d+1$. Back substitution gives integer vertex coordinates $0\le x_i\le 3^{d-i-1}$. The perturbation is injective on these vertices and lies in $[0,1)$, so it preserves every nonzero integer comparison. This realization does not claim a lower bound if numerical objective values are disclosed.

## Reproduction and limits

From the audit checkout run `sh audit-dec27/families168/replay.sh` with elan, Lean 4.34.1 and Python 3.10 or newer. The [runner](replay.sh) compiles four standalone Std files into a temporary directory and compares [25 axiom reports](expected.log). It also runs [an exact integer test](check.py) of every objective, vertex and incident direction in dimensions 1 through 7. [Recorded counts](check.log).

The checks use [Boolean vectors and optional fixed bits](Cube.lean#L7-L54) for the [upstream sets and faces][definitions]. At a sink of a face, every free coordinate must have a zero outmap bit. This says exactly that no outgoing edge stays inside the face. On a one-dimensional face uniqueness forces one direction for the edge. A [query in the upstream problem][oracle] returns the same indicator bits. [Our trees](Search.lean#L75-L87) can therefore be read as ordinary deterministic trees in that model. The file does not import the upstream development. The correspondence, geometry, class counts, reduction consequences and asymptotic estimates are written arguments.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L13-L23
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L41-L43
[applications]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L7-L9
[closing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/closing.tex#L23-L27
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L44-L48
[schedule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L50-L60
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L96-L128
[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L23-L44
[oracle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L68-L84
[explicit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L37-L44
[pivot]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L66-L74
[adaptive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Main.lean#L109-L123
[values]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L56-L67
[sw]: https://people.inf.ethz.ch/emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3
[learn]: https://www.cs.umd.edu/~hanshao/848p/9-online.pdf#page=2
[count]: https://arxiv.org/pdf/1012.1573#page=6
[lp]: https://arxiv.org/pdf/1012.1573#page=4
[bw]: https://arxiv.org/pdf/2302.14585#page=11
