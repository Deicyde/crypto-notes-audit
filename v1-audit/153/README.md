# Note 153 · Exactly when a small circuit defeats the negative labels

**The exponential lower bound survives.** The proof needs a good layout for each fixed circuit. Reversing those quantifiers is impossible. For **every** pair of parameters $(\kappa,\rho)$, some linear-size monotone circuit defeats even the final negative-label requirements. We can also fix the circuit first and compute its exact failure probability.

[Finding 82][prior] tested a single gate after bounded deletions. Here the obstruction applies directly to Lean's [`Tracks` predicate][tracks], independently of how inputs are deleted. The circuit tests a step of the proof. It rejects every perfect matching, so it cannot decide matching.

## The test

Use the [Lean construction][blow] before degree reduction. There are $v=2m$ nodes including the closed hole, [$d=8^8$ colors][degree], $L$ blocks per node and $k=\lfloor v/(40d)\rfloor$. Set $r=k+1$. The layout $\kappa$ chooses external blocks and decoy sets. The parameter $\rho$ chooses active indices and masks. For fixed $\rho$, let $S_g$ be the set of **all raw negative tables** $x$ on which gate $g$ rejects the graph. Write $P_g$ for the vectors $b$ for which some $x$ in the [encoding support][encode] belongs to $S_g$.

Tracking requires a label $D_g\subseteq P_g$ at each gate. Each label is a [union of subcubes][width] fixing at most $k$ coordinates each. A gate rejecting every raw table gets the full label. Whenever earlier rejection sets cover a gate's rejection set, their labels must cover its label too. In particular this holds for the children of an AND.

Choose a tree rooted at the closed hole with $r$ other nodes. Such a tree exists. The [colored permutations][expand] give equally many pigeons and holes in each component. A component with at most $m/9$ pigeons would contradict expansion. This leaves room for the tree under $m\ge90(d+1)$.

Guess one block at each of the $r$ nodes. Build a branch for **each possible** marked vertex of the closed hole. Their number depends only on the fixed gadget sizes. Consider the branch with the correct root vertex.

1. Start a signal at that vertex. Along each tree edge, signal a minus vertex of the child's guessed block if some signaled minus vertex of its parent is joined to it by a present edge. Use an OR of ANDs. [Minus vertices at adjacent nodes are on opposite sides][side]. The [host contains these edges][host], and the [negative graph][cut] keeps precisely those whose endpoints agree in marked status. On every raw table this propagates only through marked vertices, at most one per guessed block.
2. At each of the $r$ ordinary nodes use the same operation inside its guessed block to read the marked plus vertex. Assign the plus positions distinct residues modulo $T=dJ_P$ within each block. Compute the sum of these $r$ residues with one signal per possible residue. To add two lists, output $\bigvee_{i+j=z}(A_i\land B_j)$ for residue $z$ modulo $T$. If any node has no signal, the sum has none. Otherwise exactly one sum signal fires.
3. For each $z$ let $E_z$ be the OR of all sum signals **except** $z$. Make $H=\bigwedge_z E_z$. On every raw table at least one $E_z$ rejects, so $H$ rejects. Feed all branch outputs directly into one unbounded AND gate. No negations are needed. Each branch costs $O(r)$ gates, including inputs, with constants depending only on the gadget.

On a perfect matching no sum can fire. Reading even the first child's plus position requires two different present edges incident to its minus vertex.

## An exact probability, without a deletion budget

If every guessed block is active, each of the $r$ ordinary nodes supplies exactly one marked pair in its guessed block on every encoded table. [Its plus position][pair] is an injective function of the local color $b_u$ for fixed $\rho$. The set $P_{E_z}$ is precisely the set where the sum equals $z$. Changing any one of the $r$ colors changes that sum. No such set contains a nonempty subcube fixing at most $k$ coordinates. Thus all $D_{E_z}$ must be empty, contradicting their required coverage of the full $D_H$. One correct root branch suffices because tracking applies at **every** gate.

Now include $1\le M\le L^r$ distinct block guesses in one circuit, using the same single final AND over all branches. If every guess misses at least one active block, **exact labels work**. Within each branch, including a wrong root guess, the joint support of the entries read depends on at most $k$ colors. [Inactive external entries are empty and internal decoys are independent of $b$][showing]. Thus each $P_g$ in that branch is a width-$k$ DNF. The final AND always rejects since a correct root branch is included. Taking $D_g=P_g$ preserves every cover by using the same witnessing table at the covering gate.

For each fixed $\rho$, the [independent uniform injections][law] make the active block tuple uniform on $L^r$ possibilities. Consequently

$$
\Pr_{\kappa}[\text{no negative tracking exists}]=M/L^{k+1}.
$$

This is exact for these circuits. For any list of $M$ proposed parameter pairs, a circuit with $O(Mr)$ gates defeats them all by including the distinct guesses they induce. A single guess already rules out one universal pair for tracking all linear-size circuits. The test concerns arbitrary circuits, including those that fail to decide matching. The size comparison with $2^v$ holds for sufficiently large $v$.

## Why the proof still works

The [actual constants][lengths] and [tolerance][tol] give $L\ge 8^{1202\cdot40d}$. Thus $L^r>2^{3606v}$. Even $2^v$ guesses have failure probability below $2^{-3605v}$. This last comparison only measures this family of tests.

For an arbitrary fixed circuit of at most $2^v$ gates, the [negative approximation][neg] holds for every fixed $\rho$. The [tracking proof][bound] chooses deletions before drawing $\kappa$ and bounds the probability of failure across all its gates by $3/2^v$. The positive side fixes $\kappa$ first. The [joint argument][both] uses the product law and $6/2^v<1$ to obtain one pair working for this circuit. The [expander strategy][strategy] and [walk][walk] then rule out a circuit of this size that accepts all encoded matchings and rejects all encoded negatives.

The [embedding into a union of matchings][blueprint] followed by [splitting vertices into paths][split] preserves hardness by [substituting edge bits or constants without enlarging the circuit][reduce]. The [padding bound][pad] gives $Bq^2\le n\le 4Bq^2$ for a fixed number $B$ of vertex kinds and torus side $q$, once $n\ge B$. The [adjacency algorithm][logspace] uses logarithmic space. The [final proof][main] therefore gives exponent $2q^2\ge n/(2B)$ for every sufficiently large $n$, first on one explicit subcubic family and then on the complete graph. This matches [Theorem 1.1][paper]. No layout shared by different circuits is required.

## How many pairs would suffice in advance?

Suppose one wants a fixed list of pairs such that every circuit with at most $s=2^v$ gates admits positive and negative `Tracks` families at some pair in the list. The construction above forces a list of size $\Omega(s/v)$, since a circuit of size $O(Mv)$ defeats any $M$ listed pairs.

**Sharing gates improves the lower bound to $\Omega(s)$.** Traverse the tree in depth-first order, crossing each edge twice. Keep a state consisting of the current minus position and the running sum modulo $T$. For each crossing require the corresponding edge. On the first visit to a child also require the edge to its plus position and add that position's residue. Encode allowed transitions as Boolean matrices and compose them by OR of ANDs. The number of states is constant in $v$. From the correct root there is at most one walk on every raw table, since the next minus vertex must be marked and the mark in a guessed block is unique if present. The return visits therefore agree with the outward ones. The same $E_z,H$ contradiction applies on a hit.

Divide the $2r$ steps into pieces of length at most $a=\lfloor v/(2\log_2 L)\rfloor$. For large $v$ there are a bounded number of pieces. Each piece, including its starting point, queries at most $a+1$ guessed blocks. Precompute the transition matrix for every assignment to those blocks, at cost $O(vL^{a+1})=o(s)$ over all pieces. Each chosen guess now costs a constant number of gates to join its pieces and perform the final residue test for all possible roots. Hence $M$ listed pairs can all be defeated by $O(M)+o(s)$ gates. Taking $M$ below a sufficiently small constant times $s$ fits the budget. This argument needs only the obstruction on hits, so any extra unused gates cannot help the labels.

Conversely $O(s^2/v)$ independent draws suffice with positive probability. The host has $O(v^2)$ possible input variables for fixed gadgets. Each of the [at most $s$ gates][gates] chooses one variable or one of two gate types and a subset of its predecessors, giving $2^{O(s^2)}$ circuits including output choices. For a fixed circuit the probability that all $M$ pairs fail is at most $(6/2^v)^M$. A union bound gives the upper estimate. Thus the necessary list length is exponential in $v$, even though the proof can select just one pair after seeing the circuit.

## Reproduction

Run `python3 -B check.py | diff -u check.log -`. The [checker](check.py) tests a two-color tree with $J_P=L=2$, $J_H=1$, $k=1$. It checks the correct root on all raw local entries and enumerates 25,344 contexts including the relevant masks, active locations and internal allowed sets. It checks every gate on missed guesses and the covering contradiction on hits. These [small tests](check.log) exercise the encoding and use toy parameters outside the theorem's size assumptions. The general proof above is written mathematics based on the pinned sources. No Lean rebuild was performed.

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/7a2a22c29e703300c9ed0a736a740a4cc006b82f/formula-matching/Active.md#L41-L61
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/intro.tex#L6-L10
[tracks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Labeling.lean#L17-L23
[blow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/BlowUp.lean#L44-L76
[encode]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Encoding.lean#L35-L56
[width]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Walk.lean#L19-L20
[expand]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Pigeons.lean#L16-L24
[host]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Inputs.lean#L66-L74
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Inputs.lean#L185-L196
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Encoding.lean#L38-L43
[showing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/LongTables.lean#L81-L94
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/LongTables.lean#L144-L146
[lengths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/BlowUp.lean#L22-L30
[tol]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Approximation.lean#L98-L103
[neg]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Conditions.lean#L106-L133
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Labeling.lean#L30-L73
[both]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Labeling.lean#L94-L125
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Walk.lean#L66-L85
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/DegreeThree.lean#L86-L99
[reduce]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Hardness.lean#L24-L34
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L100-L115
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/LowerBound.lean#L22-L61
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Expander.lean#L59-L62
[side]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Inputs.lean#L37-L40
[strategy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Strategy.lean#L148-L153
[blueprint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Explicit.lean#L35-L57
[logspace]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/InLogSpace.lean#L18-L35
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L18-L37
