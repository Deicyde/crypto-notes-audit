# Note 139, Theorems 1.2 and 1.3 — what the promises and the checker buy

**No main-theorem defect found.** Both lower bounds demand success on every promised input. A constant answer can nevertheless pass the literal relations on almost all independent uniform input bits. For the **specific Lean matrix**, the fraction of diagonals satisfying the promise is $2^{-\Theta(n)}$. This last estimate is an audit calculation below. It uses the actual graph and port order, including the active coordinates, so it is stronger than a padding observation. The linear checker also has a sharp limitation. A linear-size exact Boolean checker for the first bit alone needs a growing number of auxiliary certificate bits.

## Compare the statements with the proof

The [two paper statements][intro] match the [Lean statements][statements] and [input predicates][tasks]. In [`NeedsMoreThan`][cost], the Boolean circuit must be correct everywhere, and a quantum circuit must give a correct **whole answer** with probability at least $2/3$ on each input. Each exponent is chosen before the fixed gate arity $k$. The [wired statements][wired] and [their proof][wiredProof] specialize the more general bounds to the paper's circuit model, taking the unitary bounds at arity 12.

* **Sorting.** Set $M=2^w$. Distinct $w$-bit keys at $M$ positions have to form a permutation. The condition `sorted (key i) = word i` for every $i$ therefore fixes every output word. Output keys in sorted order would already be constants. The [paper reindexing][sortPaper] and [Lean reduction][sortProof] agree. After removing padding the key at $j$ is $\pi^{-1}(j)$, so pairing the sorted output with $Y$ gives the required permuted inner product. Lean budgets three gates per payload bit for the inner product and takes a smaller positive exponent in this deduction. For each fixed arity the proof finds arbitrarily large power-of-two widths with cost greater than $w^{1+c}2^w$. [The common lengths result][sortMain] also gives the parity bound there. No all-width claim follows.
* **Solving.** [The proof][solveProof] chooses a single [explicit matrix family][explicit] and exponent before the arity. For each fixed arity it gives the lower bound $n(\log_2 n)^c$ at every sufficiently large $n$. The [embedding][embed] sends invertible small instances to instances where only the intended answer satisfies `FirstCoordinate`. The [last step][unit] proves invertibility of the larger matrix and obtains a solution before invoking the implication. [The predictor][predict] uses correctness precisely on this restriction. No frequency of invertible masks in a uniform sample is required.
* **Checking.** For any fixed sparse $A$, [`checking_is_easy`][checker] uses at most $7n$ Boolean gates to decide $(A+\operatorname{diag}u)x=v$ for *all* triples $(u,v,x)$, singular systems included. The circuit may depend on $A$. It receives all of $x$. It need not decide invertibility or verify an isolated proposed first bit.

Here is a consequence of the last distinction. Suppose that on promised pairs a deterministic $s$-gate verifier accepts a proposed bit $b$ with **some** $h$-bit witness if and only if $b$ is correct. Fix $b=1$, hardwire each witness in a fresh copy and OR the outputs. [These gate rules][gates] give a solver of size at most $2^h(s+1)-1$. Hence

$$2^h(s+1)>n(\log_2 n)^c.$$

In particular $s=O(n)$ requires $h\ge c\log_2\log_2 n-O(1)$. With no witness, fixing the bit to one already gives the solver. The actual checker can use the remaining $n-1$ solution bits as witnesses. This argument concerns exact deterministic verification, with no claim of a matching certificate upper bound.

## A distributional stress test

For sorting, independently uniform keys satisfy the promise with probability $p=M!/M^M\le 2^{-M/2}$ for $w\ge1$, by bounding the first half of the factors by $1/2$. The all-zero output passes `Sorts` on a fraction $1-p(1-2^{-wM})$ of independent uniform keys and words. On the promise its success is only $2^{-wM}$.

For solving, write $D=A_n+\operatorname{diag}u$, using [`hardMatrix`][matrix]. For uniform $u$ let $p_n=\Pr[D\ \text{invertible}]$. For $n>0$ and independent uniform $v$, the constant zero answer satisfies `FirstCoordinate` with probability $1-p_n/2$. This is because a fixed invertible $D$ sends uniform solutions to uniform right-hand sides. Even an arbitrary answer depending only on $u$ has success exactly $1/2$ conditional on the promise. The estimates proved below are

$$p_n=2^{-\Theta(n)},\qquad \Pr_{u,v}[\exists x,\ Dx=v]=2^{-(1+o(1))N},\qquad N=\lfloor n/(3g)\rfloor,$$

where $g=42(k+1)^2$ and $k=\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor$ for large $n$. If $x$ is also independently uniform the checker accepts with probability exactly $2^{-n}$, since $u,x$ determine $v$. These are different questions. None gives an algorithm on all promised inputs. The [upstream account][differences] explicitly distinguishes this one-block witness from the paper's construction and sets aside its separate average-case result. We draw no conclusion about that other construction or distribution.

### Eliminate the port variables for every diagonal

Use the [actual rows and ports][ports] with arbitrary diagonal bits, including masks outside the reduction. The graph is [symmetric with degree at most $g$][degree] on $0,\ldots,N-1$. At each vertex $i$, number its neighbors in increasing order from zero. Write $p_i(j)$ for the number below $j$. At port $a<g$ denote the three variables by $x_{ia},y_{ia},s_{ia}$ and the corresponding mask bits by $z_{ia},t_{ia},r_{ia}$. All operations are over $\mathbb F_2$. The homogeneous equations, with $s_{i,-1}=0$, are

$$
\begin{aligned}
y_{ia}&=z_{ia}x_{ia},\\
x_{i,a+1}&=(1+t_{ia}z_{ia})x_{ia} &&(a<g-1),\\
s_{i,g-1}&=t_{i,g-1}z_{i,g-1}x_{i,g-1},\\
s_{i,a-1}&=(1+r_{ia})s_{ia}+
\sum_{j\sim i:\ p_i(j)=a} y_{j,p_j(i)} .
\end{aligned}
$$

As a side check, even **after** arbitrary diagonal toggles this witness retains row and column weight at most three. The last product row replaces the two-copy term by one sum term. The sum row already has its own diagonal position. A remote product belongs to at most one sum row by the [reciprocal port formula][mates]. The Lean support check keeps the two product-row cases separate. For general `Sparse A` the same strengthening fails. Start with rows `0111, 0100, 0010, 0001` and toggle only the first diagonal position. The new matrix is invertible with a row of weight four.

Put $L_{ia}=\prod_{b<a}(1+t_{ib}z_{ib})$ and $R_{ia}=\prod_{b<a}(1+r_{ib})$. The $N$ initial copies $x_{i0}$ determine all copies and products by forward substitution and then all sums by backward substitution. The only remaining constraints are the $N$ equations at $s_{i,-1}$. Their matrix $B$ has entries, for $a=p_i(j),\ b=p_j(i)$,

$$B_{ij}=[j\sim i]R_{ia}z_{jb}L_{jb}+[i=j]R_{ig}t_{i,g-1}z_{i,g-1}L_{i,g-1}.$$

Both terms may occur on a loop. Each of the $P=n-3gN<3g$ padding variables is free precisely when its mask bit is zero. Thus

$$\operatorname{nullity}D=N-\operatorname{rank}B+\#\{\text{zero padding bits}\}.$$

### Bound rank by independent events

Let $d_i=p_i(i)$ count smaller neighbors. Mark row $i$ if $R_{i,d_i}=1$ and column $i$ if $L_{i,d_i}=1$. The $2N$ events involve disjoint sets of random bits. Their respective probabilities are $2^{-d_i}$ and $(3/4)^{d_i}$. If $B_{ij}\ne0$ with $i\le j$, row $i$ must be marked, including for the terminal diagonal term. If $i>j$, column $j$ must be marked. Splitting off the marked rows leaves a matrix supported on the marked columns. Consequently rank is at most the total number of marks.

It matters here that almost every vertex has $\Omega(g)$ **smaller** neighbors. To see this, set $h=\lfloor k/4\rfloor$ and $c=\lfloor i/6\rfloor$. Take $0\le a<h$ with bit $a$ of $c$ equal to one and $h\le b<2h$. The allowed digit and grid lengths $2^a,2^b$ give the following cell distance by the [stride definition][matrix] and [adjacency rule][adj]:

$$\Delta_{ab}=2^{b+\lfloor(c\bmod 2^b)/2^a\rfloor}3^{c\bmod 2^a}.$$

Indeed `stride d l` simplifies to $2^{\lfloor l/d\rfloor}3^{l\bmod d}$. As $a$ runs through selected one-bits the exponent of three strictly increases. At fixed $a$ the exponent of two strictly increases with $b$. Thus the distances are distinct. They are at most $2^{2h+2^{2h}+2^{h+1}}=n^{o(1)}$ since $\log_2 n\ge2^{4h}$. For $c\ge\sqrt n$ and large $n$, all six vertices of each cell $c-\Delta_{ab}$ are earlier neighbors.

The ignored initial cells contribute $O(\sqrt n)=o(N)$ vertices. In each complete block of $2^h$ cells the low $h$ bits run over the full cube, with weight of mean $h/2$ and variance $h/4$. At most a $4/h$ fraction have fewer than $h/4$ ones by Chebyshev. The incomplete block contributes $O(2^h)=o(N)$ vertices. Hence $d_i\ge6h(h/4)\ge h^2$ except at $o(N)$ vertices.

Fix $0<\varepsilon\le1$. Rank at least $\varepsilon N$ requires at least $\varepsilon N/2$ marks at typical vertices eventually. A union bound over subsets gives

$$\Pr[\operatorname{rank}B\ge\varepsilon N]\le 2^{2N}(3/4)^{h^2\varepsilon N/2}=2^{-\Omega_\varepsilon(n)},$$

since $h^2N=\Theta(n)$ and $N=o(n)$. Invertibility requires rank $N$. Conversely, set only the self-loop $z$ bits and padding bits to one. Every vertex has a loop for large $n$ and this gives $B=I$, hence $p_n\ge2^{-n}$. Finally, for fixed $u$ the image fraction is $2^{-\operatorname{nullity}D}$. Its mean is at least $2^{-N-P}$ and at most $2^{-(1-\varepsilon)N}+2^{-\Omega_\varepsilon(n)}$. Use $P=o(N)$ and arbitrary fixed $\varepsilon$ to get the claimed exponent.

## Replay and limits

Run `sh replay.sh` here with Lean 4.34.1 via elan and Python 3. The reference files contain the [Lean reports](expected.log) and the [finite checks](expected-python.log). The runner rejects placeholders, treats warnings as errors, checks 19 axiom reports, and compares both outputs.

* [Ports.lean](Ports.lean) proves three-position row and column covers under the stated support condition and proves the two Boolean propagation identities.
* [Stride.lean](Stride.lean) copies the stride formula and proves simplification and injectivity of the selected distances for arbitrary natural parameters.
* [Promise.lean](Promise.lean) checks exhaustive witness search, its integer cost implication, the marked-entry implication and the factorial inequality.
* [check.py](check.py) compares direct elimination against the compressed formula for all masks on three toy instances and for six masks at each of four sizes of the transcribed graph. It checks degrees, support, sample sorting cases and selected offsets through $h=6$.

These are independent Std lemmas and finite cross-checks. The source matching, linear algebra, probability, asymptotic estimates and circuit composition are written arguments. No upstream project rebuild or complete Lean formalization of the new estimates is claimed.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/intro.tex#L17-L29
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements.lean#L28-L42
[tasks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L63-L75
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L25-L42
[wired]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements/Wires.lean#L21-L33
[wiredProof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Wires.lean#L67-L78
[sortPaper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L43-L45
[sortProof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Sorting.lean#L13-L58
[sortMain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Main.lean#L41-L49
[solveProof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems.lean#L58-L74
[explicit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/HardMatrix.lean#L131-L146
[embed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/Embedding.lean#L155-L179
[unit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/Systems.lean#L92-L110
[predict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/Predictor.lean#L89-L99
[checker]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems.lean#L76-L93
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L7-L11
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/HardMatrix.lean#L21-L43
[differences]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/README.md#L46-L53
[ports]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/Sparsify.lean#L28-L75
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/HardMatrix.lean#L54-L93
[mates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/Sparsify.lean#L90-L113
[adj]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/LinearSystems/GridSystem.lean#L56-L59
