# Note 175 · Which games force the algorithm to name the winner?

**The [forced-answer example](../../v1-audit/175/Winner.md) survives. Its use of arbitrary games is essential.** On the exact names used in the formal reduction, a procedure promised a genuine refutation game can determine the actual winner with at most

$$
3\sum_{k=0}^{S-1}(W_k+1)
$$

valid oracle queries. Here $W_k$ is the number of equations on line $k$. The procedure needs only the root and oracle. It need not be given the refutation, the widths or $S$. This is a **query bound**. Computing the winner after making the queries may still take exponential time.

In the earlier example Alice wins. At $n=12$ our procedure learns the reachable game in 1,208 queries and checks the result against all 65,612 reachable positions. Any deterministic procedure returning Bob there while satisfying [Theorem 1.2][main] on all games needs at least $2^{12}=4,096$ queries. This finite comparison does not assert that the published time bound forces any particular answer already at $n=12$.

## Check the two promises

[The paper][paper] and [formal statements][main] require two different outputs. Theorem 1.1 names an unsatisfiable side. Theorem 1.2 names a player with no winning strategy of size at most $s$, on **every** finite acyclic game. The [reduction][reduction] takes $s=3S$. An assignment satisfying a side supplies [a small winning strategy][honest] for its player, so the named side cannot have a solution. This implication suffices.

In [the worked family](../../v1-audit/175/Winner.md) $S=11n+9$. With $x=u=0$ the two possible $b$ choices in Alice's clauses make both values of each $y_i$ impossible. Bob's clauses force $t=0$, then every $z_i=1$, then contradict the last clause. This is a genuine tie between two unsatisfiable sides. There is one consistent value for each shared bit. [Finding 104](../../v1-audit/175/README.md) concerns a separate named corollary admitting contradictory entries. The [criterion for that discrepancy](../shared175/README.md) never applies to this example.

I checked the line priorities against [the actual search][search]. In particular the equality $y_i=z_i$ cuts $E_i$ in half but the opposite half is split between two different mismatch lines. The earlier $z_i$ split has both premises. On $C_{i,b}$ the first working split asks for $y_i$. The $t$ split comes later. Alice must copy each Bob choice to avoid the mismatch axioms. At $E_n$ all $2^n$ histories therefore occur. Counting four initial positions, $6\sum_{i<n}2^i$ positions in the matching rounds, $2\cdot2^n$ at $E_n$ and $3n+2$ in the suffix gives $8\cdot2^n+3n$ for her smallest winning set.

Turn any one of those $E_n$ entries into a Bob terminal. Bob follows that history. Every mismatch goes to the matching pair of Alice axioms. Both possible Alice replies must be covered, giving four initial positions, $2+3+5$ per round and one final terminal. This costs $10n+5\le3S$. The modified game still satisfies the [game definition][game]. If a deterministic algorithm misses this entry, its entire dialogue remains unchanged, so a correct answer on the modified game forces the same answer, Alice, on the original. The [formal algorithm][algorithm] uses [a fixed number of queries][budget] with $d=\lfloor\log_2(3S)\rfloor+2$. Its query count $(2^d+1)(d+2)2^{288d^3}$ is $2^{o(n)}$. Hence the forced answer follows eventually.

This last implication applies to **every** machine witnessing Theorem 1.2 for the standard position encoding. The [code][code] uses $2k+1$ bits for the line index, at most $4W_k+1$ for the list, at most five for the optional answer and two for the pairs. Thus all names have length at most $2k+4W_k+9\le26n+37$. Each [question costs at least one step][charge]. With $s=3S$ and these linear name lengths, every fixed quasipolynomial bound in Theorem 1.2 is $2^{o(n)}$. The cutoff can depend on the witness. This argument makes no claim about a machine that only promises Theorem 1.1 and can inspect the formulas directly.

**A one-entry change cannot be another refutation game on these names.** In [`Dispute.node`][search] the terminal test at $(k,w,\mathrm{none})$ depends only on $k$. The changed entry and an unchanged entry have the same line number and different terminal status. [`terminal_uniform`](Affine.lean) proves this syntactic obstruction. The earlier argument explicitly allows its modified game to come from outside the reduction. On the original examples, even a different family of modifications confined to the reduction could not force exponential query cost for finding the winner under that promise.

## Recovering a genuine game by its position names

The [position names][names] are triples $(k,w,o)$, where $w$ is a bit string of length $W_k$ and $o$ is empty or contains Alice's answer $i$. The [set of positions][positions] includes every feasible name, whether reachable or not. [Validity of a child][child] guarantees that the next line after Bob moves has strictly larger index. Process the discovered line indices in increasing order. Never ask about an infeasible name.

We use affine geometry over the two-element field. A set of equal-length strings is affine if it is nonempty and closed under the coordinatewise XOR of any three members. An affine basis in $m$ bits uses at most $m+1$ points. A function preserving ternary XOR is determined on the affine hull by its basis values. One implementation adds a leading 1 and uses ordinary row reduction.

### 1. Query before Alice moves

For each discovered line $k$, keep a list of common values entering that line. At the root the only value is the empty string. At subsequent lines the list will span a set containing all reachable values. Every listed value is feasible.

Feasibility is preserved by ternary XOR. For each player take assignments witnessing the three [`Possible` predicates][share] and XOR them. The fixed shared bits survive three copies, and each parity share, including its fixed offset, has the required XOR value. Thus the affine hull contains only legal queries. Query a basis of that hull. A terminal has the same winner throughout. Otherwise the two nominal moves are the two [`answer`][search] values for requested bits 0 and 1.

For each fixed requested bit this answer is affine. If there are two feasible answers at one string, XOR the two witnesses there with a witness at any other feasible string. This toggles the answer at the second string without changing its common value. Both options are consequently available everywhere, and the answer equals the requested bit. In the remaining case there is a unique answer everywhere, and ternary closure forces it to be affine. [Affine.lean](Affine.lean) checks this argument for either player.

### 2. Query after Alice moves

Take the affine hull of the returned strings $(i,w)$ at line $k$. These are Bob's positions. Both Alice's feasible answer and Bob's feasible common value are preserved under ternary XOR, as checked by `merge_second` in [Child.lean](Child.lean). This hull covers the children of the entire preceding hull since each nominal Alice move was affine.

Let its dimension be $m\le W_k+1$. Query a basis of $m+1$ points. For nominal Bob move $c$, the child line index is

$$
\operatorname{next}\bigl(k,\ i\oplus\operatorname{answer}(\mathrm{Bob},k,w,c)\bigr).
$$

The second argument is affine. As `next` takes only a single bit there are at most two line indices per move. The **pair** of indices also takes at most two values. If Bob has a forced answer, the two moves coincide everywhere. If he has a free answer, one index uses $i$ and the other uses its complement. Either way the pair is constant or splits the domain into parallel affine hyperplanes. Labelling the observed pairs by bits recovers this partition from the basis. One pair on the entire basis implies a constant pair on the whole hull.

On each part, for each move, the child's new string is affine in $(i,w)$. At a fixed destination line each coordinate of [`after`][search] asks whether Alice can realize share 1 for one extra equation given $(i,w)$. That is exactly the same preferred-bit test proved affine in step 1. The lemmas `joint_partition`, `same_part` and `same_values` check the two assertions against the source definitions.

If the pair is constant the original basis suffices. Otherwise split the queried basis into nonempty groups $B_0,B_1$ and choose representatives $b_0,b_1$. For group $a$ add the points

$$
b_0\oplus b_1\oplus y,\qquad y\in B_{1-a}\setminus\{b_{1-a}\}.
$$

They lie in the right part. Relative to $b_a$, the differences are precisely the within-group differences from both groups. These are independent because the original lifted basis was independent. Their number is $m-1$, so each completed group of $m$ points spans its hyperplane. Querying the added points gives both successor maps. Send their basis images forward to the corresponding lines.

### 3. Finish without further queries

The first stage costs at most $W_k+1$ queries. The second costs $m+1$ or $2m$, both at most $2(W_k+1)$. At a terminal the second stage is unnecessary. All forwarded points are legal by the child lemma. The two stages include the children of every represented point, so induction covers all root-reachable positions. The maps on this closed part of the game are now known. Evaluate the winner by backward induction, or recursively from the root, without further oracle calls.

This uses the actual `Position` names and the ordered children returned by `Dispute.node`. It does not cover arbitrary renamings that hide those coordinates. Theorem 1.2 allows arbitrary games and name types. Neither its time guarantee nor Theorem 1.1 is contradicted.

## Independent finite check

[learn.py](learn.py) receives just a root and a position query function in `learn`. It fits the affine maps, queries the completed bases using the formula above, and returns a lookup function for the reconstructed graph. It calls no routines from the earlier proof-search test. The fixture implements the worked family's moves directly in source line order at $x=u=0$. The test checks each reconstructed reachable node against the fixture afterward through $n=12$ at the listed sizes. Those verification calls are separate from the query budget. The two larger cases test reconstruction counts only.

For the fixture the initial questions cost four calls. At round $i$, $E_i$ costs $2(i+1)$. Each of the two $C$ and two $F$ lines costs $3(i+1)$, including the two completed Bob fibers. Each of the four Alice terminals costs one query. The last $E_n$ costs $2(n+1)$ calls and the tail costs $3n+2$. The total is $7n^2+16n+8$. In particular only $n+1$ initial entries of $E_n$ are queried. This is the cost of this procedure, with no optimality claim.

Run `sh replay.sh /path/to/crypto-notes` here with Git, elan, Lean 4.34.1 and Python 3. [The extractor](extract.py) reads the pinned definitions of shares, questions, moves and positions and their dependencies from Git. [The runner](replay.sh) compiles these and the two Lean checks with Std and warnings as errors. It compares [Affine.log](Affine.log), [Child.log](Child.log) and [learn.log](learn.log). The global basis algorithm and its count are written arguments. The check does not rebuild the upstream game solver or certify the family's search order in Lean.

[code]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L95-L122
[charge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Sanity.lean#L162-L173
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/tex/intro.tex#L13-L25
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Statements.lean#L13-L30
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Interpolation.lean#L42-L57
[honest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L253-L289
[game]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Definitions.lean#L62-L82
[algorithm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/SmallStrategies.lean#L91-L129
[budget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Games/Exploring.lean#L21-L25
[names]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L19-L40
[share]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L47-L58
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L77-L106
[positions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L114-L118
[child]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000175-res-parity-interpolation/lean/ParityInterpolation/Refutations/Game.lean#L198-L237
