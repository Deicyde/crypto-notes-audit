# Note 204 · Which assumptions reach the two graph theorems?

**Recheck of [finding 22][prior] and the [affine block example][block]. No main-theorem defect found.** Theorem 8.1 includes the exact distance condition that prevents a low-degree parity from being counted twice. Theorem 1.2 does not use the influence formula. Both proofs get a stronger distance condition from the hashes. The previous bad walk satisfies a weakened condition and fails the actual one.

## Theorem 8.1 and the influence formula

The [paper][mis] assigns each character of degree at most $d$ a set of positions, then adds up the squared Fourier coefficients for the characters whose sets contain a given position. [Lean][defs] sums over the sets themselves. The [formal statement][statement] requires the minimum distance of $V^\perp$ to exceed $2d$, before it quantifies over the tested function. All constants and the degree are chosen before taking arbitrarily large lengths. The same noise law must work for every function passing the influence test. Lean also allows $\varepsilon\ge 1$, which does not weaken the claim on the paper's range.

[Distance.lean](Distance.lean) proves both directions of the following criterion for arbitrary duplicate-free lists of positions, with order ignored.

* Every nonempty set of at most $2d$ positions has odd parity on some word in $V$ if and only if distinct sets of at most $d$ positions define distinct parities on $V$.
* For any consistent choice of a shortest set for each parity, this is also equivalent to agreement of the coordinate membership tests for **every** low set and its chosen representative.

A collision produces a nonempty symmetric difference of size at most $2d$ with identically even parity. Conversely, cut such a difference into two disjoint pieces of size at most $d$. Their parity functions coincide. At least one piece disagrees with the chosen representative at some position. The Lean check concerns indexing. Under the condition, each low set contributes exactly once, with the same character and hence the same coefficient. The [original sum bijection][bijection] checks that last step directly on the source definitions.

The test is nonvacuous. The [upstream parity example][balanced] shows that the constraints in Theorem 8.1 allow a balanced Boolean function with all low influences zero at sufficiently large lengths.

## Theorem 1.2 and how the walk is normalized

The [paper][theorem] and [Lean][sse] require a **weighted** graph. They count eigenvalues with multiplicity and test all nonempty sets up to a fixed positive fraction of the vertices. Lean takes arbitrarily large dimensions $m$ over the binary field, giving arbitrarily large orders $M=2^m$. The exponent and the small-set cutoff are fixed before choosing $m$.

For an indicator of a set of density $p>0$, stability is the joint probability that a uniform vertex starts and finishes inside the set. Expansion is one minus stability divided by $p$. This includes self-loops. The [walk and cut definitions][defs] use transition probabilities and divide the outgoing mass by the size of the starting set. The [basis change][cayley] preserves eigenvalue counts and this ratio. The independent `normalization` check in [Block.lean](Block.lean) counts internal and exiting transitions for any finite list of moves with repetitions. At $\eta=1/4$ it proves, after clearing denominators, that stability at most $p/4$ is equivalent to expansion at least $3/4$.

The [small-set proof][proof] bounds the low-degree contribution by $(\eta/2)p$ using the [fourth-moment bound][moment] with distance greater than $4d$. It bounds the remaining contribution by $(\eta/2)p$ using the [eigenvalues][noise]. This gives the claimed expansion. Distinct singleton characters give at least $2^n$ eigenvalues above or **equal** to the threshold. Lean uses $\alpha=1/(C+1)$, slightly smaller than the paper's $1/C$ when $C>0$. The theorem asks for some positive exponent.

## Why the previous counterexample stops short

In [Theorem 7.1][maps], each set of up to $100d$ positions has a positive chance of being separated for the losses used by [both callers][callers]. For each such set one supported separating hash is enough. A bucket containing one of its positions then meets the set exactly once. The independent `guards` proof and the [source distance lemma][distance] give both distance bounds. The [majority proof][majority] supplies the stronger one at the restriction step.

The [earlier example][block] puts affine functions on a block of $q=2^m$ points and hashes the block into two buckets. It cannot separate even three points in that block. Its failure under **pair separation alone** is real. For the set of words zero on that block, a step exits precisely when it is nonzero somewhere on the block. Every nonzero affine step has weight at least $q/2$. If each bit flips with probability at most $1/8$, the expected weight is at most $q/8$, hence the exit probability is at most $1/4$. No independence between bits is needed. [Block.lean](Block.lean) proves this for every finite sample list under the affine identity and permutation of positions by translations. The expectation argument applies unchanged to arbitrary real probabilities.

The [paper's parameter inequalities][choice] allow $d=15$ at $\eta=1/4$, with $\beta=1/(64\cdot9^{15})$. The least block dimension meeting this cutoff is 53 since the zero block has density $1/(2q)$. Given the earlier example's eigenvalue multiplicities, the mean return is
$$
\frac{1+(2q-2)(3/4)+9/16}{2q}=\frac34+\frac{1}{32q}=\frac34+2^{-58}.
$$
The last equality uses $m=53$. The new checks certify the arithmetic, including failure of $d=14$ and $m=52$. The proof in Lean [chooses some sufficiently deep degree][proof], without promising the least one. No particular choice of $\beta$ is required by the existential theorem.

## Replay and scope

Run `sh replay.sh` here with Lean 4.34.1. The [script](replay.sh) checks both Std-only files, rejects proof placeholders and compares ten dependency reports with [expected.log](expected.log). These are independent finite models. They do not import the upstream project or formalize real Fourier analysis, the construction of the hash list, or the derivation of the example's eigenvalue multiplicities. The source comparisons use commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/53405dc65b7f22c9e5d5a6f87fb907f871a636c9/v1-audit/204/README.md
[block]: https://github.com/Deicyde/crypto-notes-audit/blob/53405dc65b7f22c9e5d5a6f87fb907f871a636c9/v1-audit/204/Distances.md
[mis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/expanders.tex#L45-L60
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Definitions.lean#L114-L134
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L94-L107
[bijection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Influences.lean#L46-L60
[balanced]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Examples.lean#L68-L99
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/intro.tex#L19-L28
[sse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Statements.lean#L41-L48
[cayley]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Cayley.lean#L48-L92
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Expanders.lean#L48-L103
[moment]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Degree.lean#L106-L122
[noise]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Noise.lean#L70-L98
[maps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/test.tex#L5-L25
[callers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Main.lean#L113-L117
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test/Buckets.lean#L119-L135
[majority]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Walk/Majority.lean#L39-L75
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/expanders.tex#L20-L32
