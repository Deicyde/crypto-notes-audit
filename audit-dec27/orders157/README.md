# Note 157 · How many different matrices must the algorithm return?

**Only $\Theta(\log\log X)$ distinct matrices are necessary to answer the first $X$ requests in Theorem 1.3.** This is the best possible order of growth. Any algorithm satisfying the theorem can be converted to one with this property, preserving the same NP oracle and using only matrices it already returns. The new algorithm’s orders increase monotonically, allowing repeats. For the finitely many requests below its starting point, use a fixed matrix of order one.

The [paper][paper] and [Lean statement][claim] agree. Theorem 1.1 asks for a matrix of the requested size. In Theorem 1.3 one requests a bound $x$ and receives a matrix of order $k$ with

$$
x^{1/3}<k\le x,\qquad\text{equivalently}\qquad k\le x<k^3.
$$

Crucially **both rigidity thresholds depend on $k$ alone**. The [construction][algorithm] obtains the matrix where a prover aborts and [checks the actual order][check]. Its choice remains valid for every integer request from $k$ to $k^3-1$. The result below concerns what the theorem guarantees to callers. It does not say that the implementation in the proof repeats this many answers or that other algorithms cannot meet every exact dimension.

## Choose the largest available order

Fix the prime, a witness $A$ and an integer $b\ge2$ beyond which its guarantees hold, including at $b$. Write $k(y)$ for the order returned by $A(y)$. Start with $m_0=b$, just a starting value. For each $i\ge0$ select

$$
m_{i+1}=\max\{k(y):y\ge b,\ k(y)\le m_i^3\}.
$$

Keep the matrix for the least such $y$ attaining the maximum. All candidates have $y<k(y)^3\le m_i^9$, so a finite scan suffices. The call at $y=m_i^3$ gives a candidate strictly larger than $m_i$. Return the selected matrix on the entire interval $[m_i^3,m_{i+1}^3)$. The endpoint $m_{i+1}^3$ must pass to the next interval.

This choice **minimizes the number of distinct orders on every prefix** $[b^3,X]$ among all ways of reusing outputs of $A$ on requests $y\ge b$. Any eligible matrix answering $m_i^3$ has order at most $m_{i+1}$, so it cannot also answer $m_{i+1}^3$ or any later milestone. One output is needed per milestone, and the rule uses exactly that many. This optimality is relative to the available outputs. It makes no comparison to arbitrary rigid matrices.

## Why the count is sharp

By maximality $m_{i+2}>m_i^3$. Otherwise the later order was already available when we selected $m_{i+1}$, contradicting strict growth. Thus $m_{2i}\ge b^{3^i}$ and at most $2\log_3\log_b X+O(1)$ different matrices suffice. For the converse, query any valid solver at $x_j=2^{3^j}$ up to $X$, starting after its threshold. At $x_{j+1}=x_j^3$ it must return an order strictly above $x_j$, whereas all earlier orders in this sequence were at most $x_j$. These requests force at least $\log_3\log_2 X-O(1)$ different orders.

The new solver also leaves large gaps. In every pair of successive steps at least one goes from some order $u$ to an order greater than $u^{\sqrt{3}}$, since otherwise the two steps together reach at most $u^3$ from the first order. The stronger exact-order specification in [Theorem 1.1][first] would forbid even a single such gap past its threshold.

## Why it still runs in polynomial time

For request $x\ge b^3$, every active step has $m_i^3\le x$, so $m_i^9\le x^3$. Run $A(y)$ for all $b\le y<x^3$ once. [Inputs are unary and the order is a separate part of the output][encoding]. The number of calls, lengths of the inputs and total output length are polynomial in $x$. At most $x$ selections are needed since the orders increase by at least one and never exceed $x$. The fixed starting threshold may be included in this existential algorithm. There is no claim of computing it from arbitrary solver code.

The [oracle model][oracle] fixes the number of questions from the input before seeing any answers. Use the sum of the individual round counts, skipping zero-length blocks when locating a question. For a given answer prefix, forward only the prefix of the current block to its own query routine. Each query inherits that routine’s polynomial length bound for **every** prefix. Beyond the scheduled questions use a constant dummy query. Boolean answers have polynomial total length. The output routine splits a full transcript, evaluates each output and performs the scans, copying the winning matrix unchanged. On malformed lengths, failure to progress or exhaustion of the iteration bound it may return the fixed default. These guards keep the routines polynomial on arbitrary transcripts. On the true oracle the preceding proof guarantees progress. No test of rigidity and no additional oracle are needed.

## Replay and scope

Run `sh replay.sh` with Lean 4.34.1 in this directory. [Order.lean](Order.lean) checks the integer interval argument for an arbitrary output type and a fixed predicate on that output. It verifies the finite search bound, scan, growth, interval coverage, the two-step jump and the comparison to every competing chain of the same length. The [runner](replay.sh) checks [12 axiom reports](expected.log). The passage from real cube roots to natural inequalities, prefix counting, and implementation in the upstream machine model are written arguments. This Std replay neither imports nor rebuilds the matrix construction. See also the [independent review of the actual rigidity estimates](../../v1-audit/157/README.md).

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/tex/intro.tex#L15-L30
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Statements.lean#L33-L39
[first]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/Statements.lean#L14-L18
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/AlmostLinear.lean#L110-L126
[check]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000157-rigid-matrices-np-oracle/lean/RigidMatrices/AlmostLinear/Output.lean#L44-L54
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L98-L124
[oracle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Oracle.lean#L17-L54
