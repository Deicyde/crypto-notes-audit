# Note 177 · Finding 57 reaches an actual cutting-planes line

**Verdict.** The discrepancy occurs in a refutation of the [CNF in Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game/Formula.lean#L26-L27) after a polynomial number of legal lines. The disputed inequality has coefficients in $\{-1,0,1\}$. Rows that both tests retained until then are dropped by the paper and kept by Lean. Those rows violate the disputed inequality on exactly a quarter of all columns. Removing this line prevents the very next inference even if one may choose any two earlier premises. **The main lower bound survives.** This is a local dependency in a particular proof, with no claim of necessity in an optimal proof.

[Earlier work](../../finding-57/README.md) settled the loss estimates, and [the circuit example](../../circuit-rows/README.md) reached a wire. Here every row score comes from [the proof-to-triangle map](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/SmallCoefficients.lean#L16-L33). The first construction uses [two-premise semantic inference](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CuttingPlanes.lean#L39-L50). The final section separately checks ordinary inference.

## The row test and the available variables

Use the [standard family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L136-L153) for all sufficiently large $w$, with $M=2^k$, $2r=LM$ and vertices numbering $N$. In the [deletion induction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary.lean#L67-L86), a row competes with surviving rows of at least its score. Pin at most $w$ vertices. For each subset of pins, lower their potentials by a common positive integer, leaving the other pins unchanged. The empty subset tests the original pins. Among competitors agreeing with these new pins, every prescription of $j$ unpinned labels must have probability at most $r^{-j}$. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L7-L25) uses a uniform law on a nonempty subset. [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L14-L22) allows unequal probabilities and [requires agreement only on the pins](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L28-L34).

Write $P_i,Q_i$ for bit $k$ of the start word of copy $i$ in the two halves. The [input clauses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula.lean#L42-L44) give $P_i\le Q_i$. The [assignment](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Formula/Solutions.lean#L63-L67) uses the [encoded weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Game.lean#L75-L115) directly.

* $P_i=1$ precisely at root copy $i$ with positive potential. $Q_i=0$ if the column potential there is zero or greater than $M$, independently with probability $1/2$ per copy.
* The move word on a true edge from $u$ to $v$ is $2M+p_u-p_v$, strictly between $M$ and $3M$. Otherwise the word is zero. Its bits $k,k+1$ sum to the indicator of the true edge. Its low $k$ bits on that edge spell $(p_u-p_v)\bmod M$.

Use $w-1$ vertices in the first layer as controls and three others there as active vertices. All remaining nonroot vertices form a suffix. Let $F$ sum first-half move bits that detect a wrong copy at a control (anything except copy 0) or suffix vertex (anything except the first $L/2$ copies). For each such vertex choose one predecessor vertex and sum the top two bits over **all** predecessor copies and disallowed destination copies. Thus $F=0$ on rows precisely when these copy restrictions hold. All terms are distinct, nonnegative Boolean variables, even away from the game assignments.

## A three-position set recognized by linear tests

For a fixed root, describe an active label by its copy $c$ and residue $z=(p_{\rm root}-p_v)\bmod M$. This is a bijection. Put $s=5L/8$. The first $s$ copies are ordinary and the first $L/2$ of those give $r$ low labels. Reserve two marker labels $(s,M-1)$ and $(s+1,M-1)$, indexing copies from zero.

Adapt the [three-position counting idea](../../circuit-rows/Mass.md) so that all exclusions can be tested by sums of **nonnegative** move bits. Use the following set $W$.

1. Among triples of ordinary copies sort by the sum of the three copy indices modulo $s$, then lexicographically by copies. Within each copy triple order the three concatenated residues **decreasingly**. Take the first $H=r^3-6r^2+4$ triples of labels.
2. Include one marker and two low labels, omitting the case where both low labels are $(0,0)$. There are $6(r^2-1)$ triples here.
3. Include the four all-marker triples with an even number of second markers.

Give the last four weight $1/2$ each and all others weight one. The total is $r^3$. Each prescribed marker has mass $r^2-1+1=r^2$, and any pair involving a marker has mass at most $r$. For $j=1,2$ prescribed nonmarkers put $d=3-j$. At most $\lceil H/(s^2M^3)\rceil$ copy-sum classes are used, each allowing at most $s^{d-1}M^d$ completions in the first block. Including the second block gives at most

$$
2d r^{d-1}+\lceil H/(s^2M^3)\rceil s^{d-1}M^d
\le r^d\left(2d/r+(4/5)^j+(5/4)^d/s\right)\le r^d .
$$

The last inequality holds for all large $L$. Full triples have mass at most one. Normalization gives all the required caps.

A uniform subset would have size at least $r^3$ by the full-triple cap and at most $r^3+2$. Keeping $t$ specials thus permits at most $t-2$ ordinary deletions. Each prescribed marker can occur at most $\lfloor(r^3+2)/r\rfloor=r^2$ times. Each pair of specials shares a distinct position-marker pair, already present in $r^2-1$ ordinary triples. Their joint selection forces one ordinary deletion there. Each ordinary triple has at most one marker, so $\binom t2>t-2$ rules out every $2\le t\le4$.

## Reaching the line through actual proof steps

Start with $P_i\le Q_i$ for $i=0,1,2$. At each line, the positive score forces the root pin. Potential one is lost, and all potentials at least two survive by lowering one unit and using all nonroot labels. At score zero the rows with root outside these three copies supply an unpinned uniform witness. They have at least $r$ labels at each vertex.

For each fixed triple of active copies the forbidden residues are a union of $O(k)$ tests, each prescribing **only zero bits**. In block 1 the excluded suffix has packed integer $z<B$. For each one bit of $B$ require zero there and at every more significant zero bit of $B$. The first differing bit proves the union is exact. Empty and full exclusions are immediate. In blocks 2–3 the violation of a required all-ones marker is a zero somewhere, and the omitted low pair is an all-zero test when its copies are both zero. All other copy triples are forbidden entirely. Remove duplicate tests and any contained in another. Each remaining test then has a private witness with zeros exactly at its prescribed positions.

For every such test $D$, form $F_D$ from first-half move bits on edges out of root copies 0 and 1 only. Sum the top two bits for wrong control copies and wrong active copies relative to the specified triple. Add the prescribed low bits on the three specified active copies. Use the line

$$
P_0+P_1\le Q_0+Q_1+F_D .
$$

This follows on **every Boolean assignment** from the first two axioms because $F_D\ge0$. Its row score is $P_0+P_1-F_D$. Score one requires the root in two copies, every control in one copy and every active vertex in a specified copy. Each such position has fewer than $r$ labels, forcing $w+3$ pins. Both tests delete these rows. Every other score is at most zero, and the same outside-root witness still scores zero. Thus every forbidden triple and no allowed triple is removed among rows with the designated root and controls. Each filter encounters its private witness before deletion. There are $O(L^3(k+1))$ filters.

Now infer the disputed line from the same two axioms, followed by one addition of the third.

$$
G:\quad P_0+P_1\le Q_0+Q_1+F,\qquad
J:\quad P_0+P_1+P_2\le Q_0+Q_1+Q_2+F.
$$

For $G$ the surviving score-one rows have root copy 0 or 1, root potential at least two, $F=0$ and active triple in $W$. They must pin the root and all controls. There are exactly $r$ labels at each suffix position. The cap for prescribing the entire suffix forces all suffixes to be equiprobable. Conditioning on one preserves the active caps by the joint bounds and would preserve uniformity of any selected subset. This contradicts the count for $W$.

With unequal weights take the law on $W$ and independent uniform suffix labels. This works at every allowed pin tuple, with the residue bijection recalculated after a root shift. A unit shift works for every subset if the root potential is at least three and each control potential is positive. Those conditions are necessary by shifting each such pin alone. Thus among the common incoming score-one rows the paper keeps none and Lean keeps precisely

$$
\frac{M-3}{M-2}\left(\frac{M-1}{M}\right)^{w-1}.
$$

All columns survive through $G$. Given any already fixed entries, matching the column's outcomes on the at most two relevant start bits has probability at least $1/4$, above the [density threshold](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L132-L135). This suffices for [DenseBelow](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/DenseColumns.lean#L40-L43). Exactly $1/4$ of all columns have $Q_0=Q_1=0$.

## The next inference and the theorem

To test whether $G$ can simply be removed, take three game assignments with root copies $0,1,2$ respectively, positive root potentials, $F=0$, active labels in $W$ and $Q_0=Q_1=Q_2=0$. All violate $J$. Each satisfies every filter. Of the three initial axioms, each fails just its own. Thus without $G$ no two earlier lines imply $J$ and $J$ is too wide to be an axiom. This tests dependencies over the full Boolean domain, as required by the rule.

A complete semantic refutation can use every filter. For each full Boolean assignment take a line it violates and derive the clause excluding just that assignment. Use each filter on a different private witness with $Q_0=Q_1=0$, use $J$ on one of the three assignments above, and use violated input CNF clauses as needed elsewhere. They exist by [unsatisfiability](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Statements.lean#L14-L24). Pair clauses differing in the last bit to eliminate that bit, and repeat down to contradiction. All variable coefficients have absolute value at most one. Reversing the chronological list gives the [formal ordering](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L8-L15).

The prefix fits below $2^{w-3}$ for large $w$. The full assignment tree does not. The [lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Separation.lean#L39-L62) concerns complete refutations. Even locally the extra rows cannot supply an adversary [state](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Extension.lean#L163-L166) inside $G$'s triangle. All rows there must score one, forcing a root pin. [Safety](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Safe.lean#L23-L35) requires equality at that root copy between the pinned row potential $p\in[1,M-1]$ and the column potential. Positive conditional density would give a column there agreeing with this pinned entry, contradicting $Q_i=0$. The earlier [general loss analysis](../../finding-57/README.md) applies unchanged. Reordering or redesigning the proof could change these deletions.

## Separate check for ordinary cutting planes

The semantic construction above skips intermediate sums. [Ordinary addition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/CuttingPlanes.lean#L25-L37) needs them, so its deletion history requires another argument. Use the same three initial comparisons. Derive $F\ge0$ from its single-bit nonnegativity axioms by adding sequentially. Let $T$ be the number of lines used here, including these axioms. It is polynomial in $w$, since there are at most $2NL^2$ terms.

After $t$ of these lines, every row left by the three comparisons with $F=0$ and all control potentials at least $t$ still survives. Induct by pinning the $w-1$ controls. For each subset shift by one. Use root copies outside $0,1,2$, all active labels and the allowed suffix labels independently and uniformly. This gives at least $r$ choices per free vertex, the shifted control potentials are at least $t-1$, and the current partial penalty vanishes. Thus the induction works under both tests.

For each $F_D$ derive its nonnegativity the same way. Add it to comparison 0 and then add comparison 1. All these intermediate lines score zero outside the first three root copies. At the start of this phase the surviving rows there have density at least $1-3/L-T2^{1-w}>1/2$ in the full space, by the [per-line shift estimate](../../finding-57/README.md). It applies since the partial sums take only polynomially many scores, below [the allowed range](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Parameters.lean#L75-L86). A uniform law on this outside set meets every nonempty $j$-label cap since $2/(2r)^j\le r^{-j}$. Thus it survives throughout the phase and protects every row at nonpositive score. The two comparison additions delete the forbidden triples first at root 0 and then at root 1. The partial sums delete none.

Finally add $F\ge0$ to comparison 0, then add comparison 1 to obtain $G$. At the first addition, root-1 rows with $F=0$, active triple in $W$, root potential at least two and control potentials at least $T+1$ survive at score zero. Use the control-pin witness above with the outside roots and one more unit of margin. The outside rows used by this witness survived the entire filter phase.

At $G$, consider those same root-1 rows with potential at least three and all control potentials at least $T+2$. They arrived under both rules. The weighted law above works for every shift, because its support at root 1 still has the required margin. Uniformity is impossible even on a subset of the former competitors. The exact fraction computed for the shorter semantic history is unnecessary here. Partial penalties have constant column score and the comparison additions use at most two start bits, so the column argument still applies. Add comparison 2 to obtain $J$. In the three-witness argument, the extra partial sums are valid everywhere and the intermediate comparison-0 lines can fail only on the root-0 witness. The same local necessity of $G$ follows.

To complete this ordinary proof, use the same assignment tree. Each selected violated inequality has slack $-1$ at its assigned point and coefficients of magnitude at most one. Write the slack as $-1+\sum_v c_v d_v$, where $d_v$ is the literal indicating disagreement with that point at $v$. Add $1-c_v$ copies of the corresponding bound $d_v\ge0$ for every variable, obtaining $\sum_v d_v\ge1$. Two child exclusions add to twice the remaining disagreement sum at least one. Divide by two and round up. This reaches contradiction with every variable coefficient at most two in absolute value throughout. The constant bounds on the assignment exclusions can grow with the number of variables. This second proof is also long.

## Reproduction and limits

Run `python3 -B row_lines.py` and compare with [the log](row_lines.log). The [checker](row_lines.py) exhausts 262,144 active triples at a reduced alphabet, compares the zero-bit tests against direct membership, verifies a private witness for each test, checks all joint masses, start and move identities, and checks the final two semantic implications on Boolean inputs. This small alphabet is a local test, not an admissible standard game. The chronological and asymptotic arguments above are mathematical proofs. No full formal proof replay is claimed.


The checker also verifies the actual standard parameters at $w=256$. There are at most $(3k+1)L^3$ filters. Each has at most $4(L-1)(w+2)+6k$ penalty bits, counting the two root copies and the two indicator bits. An ordinary sum of $b$ bits costs at most $2b$ lines including the axioms, and $T\le4NL^2$. These bounds put the semantic prefix below $2^{140}$ lines and the ordinary prefix below $2^{192}$, both under $2^{253}$. This is an integer check of the size, score and density estimates, without materializing either proof.
