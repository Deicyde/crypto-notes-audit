# Note 215 · What forces the obstruction on the rim?

**The lower bounds survive.** We removed the proof that follows partial sums around the wheel and proved an exact criterion in Lean. On the published odd wheels, every residue has to be possible in a single copy of the two-terminal graph. Conversely, if every residue is possible, these wheels can be oriented. The [paper's sharpness claims][paper] and all four [formal conclusions][statements] pass this check.

The distinction matters at the first two unresolved cases. The argument in [Threshold.md](Threshold.md) shows that **no 13-edge-connected wheel of this form at modulus 7, or 17-edge-connected one at modulus 9, can be a counterexample**, even if the added triangles are replaced by arbitrary internal edges and ports may repeat. This leaves the [general graph question][problem] open.

## The exact test in Lean

A modulo-$m$ orientation makes out-degree minus in-degree divisible by $m$ at each vertex. On the [wheel][wheel], one spoke joins the hub to each of $n$ rim vertices. Each rim edge is replaced by a fresh copy of the same graph $H$ with two terminals. Write $A$ for the residues of entry imbalance attainable while balancing every internal vertex. The exit then has the opposite residue by [summing the imbalances][balance]. This is the positive form of the source's `CannotCarry` test.

For $n,m\ge1$ the [replacement proof](Rim.lean) gives the following necessary and sufficient conditions.

| Number of spokes | When the wheel has a modulo orientation |
| --- | --- |
| Odd | $m$ is odd, $n\ge m$ and $A$ contains every residue. |
| Even | Both $t$ and $t+1$ belong to $A$ for some residue $t$. |

First, `audit_closed` proves both directions of the correspondence with a cyclic sequence of attainable currents. At each rim vertex the current changes by the sign of the incoming spoke, either $+1$ or $-1$, modulo $m$. Conversely choose the orientations inside the copies independently. The prescribed signs balance every rim vertex. Summing the differences also balances the hub.

With $n$ odd the sum of signs is odd, divisible by $m$ and bounded in magnitude by $n$. If a residue were missing, subtract it from every current and take representatives in $1,\ldots,m-1$. Consecutive representatives differ by exactly the spoke sign as integers, since the error is divisible by $m$ and smaller in magnitude than $m$. This would make the sum zero. For sufficiency go forward $(n+m)/2$ times, then back $(n-m)/2$ times. On even wheels alternate two neighboring residues. This proof avoids the [original walk lemmas][walk] entirely.

## Where the cut argument stops

Write $m=2k+1$, $d=2k+i$ and take $4k+1$ spokes. The [construction][build] puts a complete graph on $4k$ internal vertices inside each copy, adds $q$ triangles and routes $d$ two-edge terminal paths through distinct internal vertices. The [layout][layout] covers every internal vertex by a triangle or a path. The [cut argument][block] excludes the residue $d-2i$ if $q+i<k$.

[Layout.lean](Layout.lean) verifies for every $i\ge0$ that such a layout meeting this budget, giving a loopless wheel of edge-connectivity at least $\min(4k+1,2d)$ without a modulo orientation, exists exactly when $k\ge2i+3$. Necessity uses $4k\le3q+d$, including overlapping triangles. Sufficiency uses $q=k-i-1$ and the [connectivity proof][cuts]. The theorem explicitly includes the budget. The [separate written proof](Threshold.md) removes that restriction and treats general internal additions.

For the published $i=0,1$, [Currents.md](Currents.md) determines every attainable residue. In the canonical layouts the missing pair is $\pm1$ for $i=0$ and $\pm2$ for $i=1$. The construction for $k=5,i=1$ gives a graph of edge-connectivity 21 with no modulo-11 orientation. [Simple.md](Simple.md) realizes this obstruction with only 2,962 vertices in a simple graph and checks its connectivity independently. The [upper bound][upper] forces an orientation at 22.

## Can one extra edge remove the obstruction?

For a canonical wheel, **one additional edge between rim vertices never suffices. Two suffice.** A single duplicate spoke suffices if parallel spokes are allowed. Give the two spokes at that vertex opposite signs and alternate two available neighboring currents around the remaining even number of steps. These claims concern changes to the graph. The unmodified examples meet the sharpness requirements.

Here is a general count that allows the extra edges to join any distinct rim vertices. Suppose $m\ge3$ and $n\ge m$ are odd, the same nonempty $A$ applies throughout, and the extra edges need only be distinct from one another. Let $B$ be the missing residues. The fewest extra edges required is

$$
|B|+
\begin{cases}
0 & \text{if two available residues are consecutive modulo }m,\\
(n-m)/2 & \text{otherwise.}
\end{cases}
$$

**Lower bound.** Let $s_j$ be the spoke signs, $e_j$ the extra incoming minus outgoing edge counts, and $d_j=s_j+e_j$. Lift the sequence of currents to integers using these increments. Its net change is a nonzero multiple of $m$. Reverse all directions if necessary to make it positive. Every missing residue has to occur strictly inside an upward jump. A jump of size $d_j>0$ skips $d_j-1$ integers and requires at least that many incoming extra edges. This gives $|B|$.

If no available residues are consecutive, every gap between successive available residues around the circle has length at least two. With just one available residue the gap is $m$. If $E$ edges were added,

$$
2E\ \ge\ \sum_j |d_j-s_j|\ \ge\ n+\sum_{j:d_j\ne0}(|d_j|-2).
$$

Each nonzero jump crosses whole gaps. Its contribution is at least the sum of the gap lengths minus two per gap. A full turn crosses every gap at least once, and all contributions are nonnegative. Consequently the last sum is at least $m-2|A|$, giving the claimed extra cost.

**Construction.** Take one positive turn, jumping from each available value to the next. A gap of length $g$ needs one positive spoke and $g-1$ extra incoming edges. For every required edge insert a stationary step with a positive spoke and a single outgoing edge to the vertex where that jump occurs. This uses $m$ positions and $|B|$ edges. Fill the remaining positions in pairs by stepping back and forth between available neighbors. If no such neighbors exist, use two stationary steps with opposite spokes joined by one edge. Each sender is distinct and each recipient is a different position from any sender, so no extra edge has to be repeated.

[The independent checker](turns.py) tested 38,914 cyclic support cases and computed minimum edge counts by enumerating the possible imbalance vectors of simple added graphs for four small parameter pairs. At the first two sharpness examples it excluded every directed single edge and counted 3,302 and 68,040 successful unordered pairs of directed edges respectively. These [counts](turns.log) are for edge choices, without multiplying by the number of orientations inside the gadgets. The minimum-edge proof is written, separate from the Lean results.

## Proof dependencies and reproduction

The [ordinary thresholds][threshold] use the wheel obstruction for the lower bound and strong orientations for the upper bound. The simple-graph result additionally uses contraction of cliques. The [odd-cut threshold][odd] instead uses splitting off and the circular-flow bound. The [dependency trace](Trace.lean) checks these distinctions in the [original](Original.log) and [revised](Revised.log) proof values.

Run `sh replay.sh /path/to/crypto-notes` with Lean 4.34.1 and an absolute `LEAN_PATH` for the upstream Mathlib build. The [replay](replay.sh) groups [48 pinned module bodies](wheel.py) into a support module and a downstream module. For the second build it removes the two walk lemmas, replaces the wheel obstruction proof and adds the layout test. It compares the Lean output and four exact Python logs. All 50 original and 58 revised axiom reports use only propositional extensionality, classical choice and quotient soundness. The traversal covers selected proof values within these modules. The rest of the repository was outside this build.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/sharpness.tex#L10-L14
[problem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/tex/sharpness.tex#L16-L18
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Statements.lean#L149-L171
[wheel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L51-L82
[balance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L90-L109
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L21-L47
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L21-L37
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L15-L44
[block]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Gadget.lean#L129-L172
[cuts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples/Wheel.lean#L156-L179
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Rounding.lean#L163-L184
[threshold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L39-L62
[odd]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000215-modulo-orientations-from-networks/lean/CircularFlows/Counterexamples.lean#L64-L75
