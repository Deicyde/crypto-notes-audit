# Note 168 · What the last bit changes, and a longer lower bound

**Recheck of [finding 97][prior].** The last test can change the cost of finding the sink on a restricted family. It leaves [Theorems 1.1–1.3][main] intact. On the authors' independent distribution, **one answer containing both objective values and the outmap** obeys the same lower bound. The extra bit is also unusually predictable for a fixed query. We quantify that below.

**Written strengthening.** Even with this joint answer, the following coefficients work in the exponent of the lower bound. Put $N=\log_2 n$. For queries the bound is $2^{(c-o(1))N^2}$. For rounds with at most $2^{n^\gamma}$ queries, replace $c$ by $c(1-\gamma)^2$ for fixed $0<\gamma<1$. Success must exceed $1/n$ in either case.

| Construction and proof | $c$ | What changes |
|---|---:|---|
| [Paper][choice] | $1/16$ | Baseline |
| Same instances, same parameter choices | $11/128$ | Release more phases inside each decoy |
| Same family | $1/10$ | Also change $P,L$ |
| Modified family below | $1/6$ | Change block sizes and retain a separate threshold on each witness |

These are mathematical deductions from the construction. The [upstream Lean bounds][statements] and [Theorem 1.3][values] retain the published constants. Local Lean checks cover specified parts of the argument. The probability and algorithmic proofs below are written proofs. We found no additional specification error here.

## From the paper to the actual answer law

The [paper][run] writes blocks and tests them, stopping a phase at its first light block, which has fewer than $h$ disagreements with the query. An all-heavy phase descends into a smaller-block instance, the decoy. The [Lean script][finish] also tests its terminal write, even on the empty set. It [immediately records][leanrun] a heavy block as a witness. That block is untouched for the rest of its phase. If the phase passes, it is discarded from the working coordinates forever. If it descends, the paper adds exactly the same block at descent. The extra early checks therefore never veto a write.

The coupling is simultaneous over **all vertices**. Expose the entire [paper tree][instance] in parent-before-child order, including all possible choices of where to pass. At a given level each choice strictly decreases the remaining set. Sorting the sets of a [Lean phase name][finish] by decreasing size recovers the sequence of removed block counts, given the initial size and block length. Distinct paths cannot alias. The [component type][components] also separates the root of each decoy from its parent and siblings. At each new node its name and working set are determined before its fresh random component is read. The [uniform string restricted to this set and its independent permutation][shuffle] give a uniform string and ordered equal-block partition, since each ordered partition has the same number of orderings within its blocks. Reading the blocks in reverse order has no effect on this law. Ignore never-used entries of the product. This gives the paper law of the full tree, hence the same joint law on targets and orientations for all addresses.

One can compute the public control tree knowing only the initial sizes. At an ordinary write a heavy test continues to the next block or descends at the end of the phase. A light test removes the prefix through that block, then the public half-size rule determines whether to finish. A refused write halts. A level-zero write always ends the run. The public tree does not reveal any block members.

* Decode the Lean list from the high part of its [numeric rank][value]. Emit paper bits $0,\neg b$ for an ordinary completed test $b$, just $0$ for a completed terminal write and $1$ for refusal when the list runs out at a pending write.
* In reverse, parse the [complemented and padded paper history][objective] to the first halt. Each ordinary test is known, refusal adds nothing and only a completed terminal write needs a further bit. In particular there are at most two Lean lists per paper answer at any address.

These rules account for the [disclosed difference][disclosed] and prove the required factorization through the Lean list and outmap. [Parameters.resists][resist] permits arbitrary fixed answers of that form. For quantum XOR queries an arbitrary classical decoding need not be executable as a single coherent call. We apply the prediction argument **directly** to the joint answer, or to either projection. We do not assume that the two XOR oracles are interchangeable at unit cost.

### How often could a missing bit matter?

On the unconditioned paper law with $L\ge1$, fill in **heavy** at a completed terminal write. Until the first ordinary light, the only possible route is the chain of all-heavy descents, unless a write is refused. If the base write completes on that route, every block of the immediately preceding phase retains at least $h$ disagreements. Their union is inside the base write, so the terminal test is heavy. Refusal needs no extra bit.

For a fixed query, expose even the unvisited blocks along this hypothetical chain. Each ordinary block of size $b$ has a binomial $(b,1/2)$ mismatch count, without conditioning on survival of the run. Since $b\ge16h$, Hoeffding bounds its light probability by $\exp(-2(b/2-h)^2/b)\le\exp(-49h/8)$. Summing over levels gives

$$
\Pr[\text{wrong reconstructed answer at this address}]
\le \frac{m}{15h}\exp(-49h/8).
$$

With one level the maximum error of **this rule** over fixed addresses is exactly $1-(1-a)^{2P+1}$ for $a=\Pr[\operatorname{Bin}(16h,1/2)<h]$. The $4P$ successive ordinary tests can be drawn as independent Bernoulli light indicators, appending unused draws after a cutoff. Indeed each passed phase leaves untouched coordinates for a fresh independent string, and tests within a phase use disjoint bits. The run reaches the zero-write cutoff exactly when there is a light at an index from $2P$ through $4P$ inclusive. At the all-zero address every such cutoff makes the terminal test light. An optimal decoder can do better at that address since the history identifies the cutoff and the query is all zero. Extending a fixed-address estimate to adaptive sequences would require another argument.

We independently recounted the small conditional example in [finding 97][prior]. After fixing the five named ones in the first block, the ordered placements of the other two named positions give rows $(110,176)$ and $(352,512)$. The unobserved independent 16-subset of 48 contains a specified position with probability $1/3$. In units of $2^{-16}$ the best conditional sink masses are $1037/1725$ versus $1048/1725$. The positive conditional difference and small unconditioned error are compatible. We also checked the disjoint regions in the original one-query argument. Once an earlier block is heavy, any later pass skips an intermediate remainder permanently. The two completions can be identical off that branch. The $P=35$ strict inequality has slack $35^2-36\cdot34=1$.

## One argument covering all three improvements

Use depth $j=0,\ldots,L$ from the root. This reverses the paper's level index $\ell=L-j$. Write $b_j$ for the block size in **depth** notation, $h_j$ for the threshold, $P_j$ for the number of phases scheduled at a node, $k$ for its starting number of blocks and $r$ for the number still active in a phase. The starting dimension is $M=k b_j$. A phase starts only if $2r>k$. At the root $M=m\le n$.

| Quantity | Unchanged family | Modified family |
|---|---:|---:|
| Positive integer inputs | $L,P,h$ | $L,P,H$ |
| $b_j$ | $16^{L-j}h$ | $4^{L-j}\cdot4LH$ |
| $h_j$ | $h$ | $(L+j)H$ |
| $P_j$ | $8^jP$ | $2^jP$ |
| Minimum $k$, attained at root | $4P_j$ | $16L P_j$ |
| Root $m$ | $4P\cdot16^L h$ | $64L^2HP\cdot4^L$ |
| Persistence fraction $\alpha$ | $1/4$ | $(8L-1)/(16L)$ |
| Error rate $\lambda$ | $h/4$ | $H/(64L)$ |

In both columns the child dimension is exactly $r b_j$, a multiple of $b_{j+1}$. The child has $16r>8k$ blocks in the first column or $4r>2k$ in the second. Thus the minimum holds at every descent. A phase can remove any positive integer number of its blocks without violating divisibility. At depth $L$ there is just one random write of the entire remaining set.

### Why changing thresholds still gives legal inputs

Keep the [write and pass rules][run]. Test each ordinary or terminal completed block at its own depth's threshold, omitting the terminal test for the paper encoding. A witness carries its **creation threshold** through all subsequent writes. Reject a proposed write if any witness, after deletion of the coordinates whose values would change, falls below its own threshold. Equal-value writes delete nothing. On acceptance shrink all witnesses at once. Rejecting changes nothing and ends the run. This is essential for the following version of the [comparison proof][compare].

1. Every surviving witness remains heavy at its creation threshold. Its surviving bits have never changed since creation, even if other bits changed and later reverted.
2. At the first differing ordinary test, say heavy at $v$ and light at $u$, the light side never touches that block again. On the heavy side it remains untouched or becomes a witness. The final survivors therefore have at least the block threshold of disagreements with $v$ and fewer with $u$, measured against the same bits. This also applies to a differing final test when included, since both sides then halt.
3. At the first differing write, take **any** witness causing refusal on $u$. The writes, vector and witness lists coincide up to this action. The set $S$ left by deleting proposed changes is light for $u$ at that witness's threshold. Acceptance on $v$ preserves that very remainder with the very same threshold, even if several other witnesses caused refusal on $u$. The final survivors on $v$ form a subset of $S$, keep its old values and remain heavy. The refused run keeps the old vector.

Thus in either case some coordinate has $t(v)_i=t(u)_i=u_i\ne v_i$. Equal histories give equal targets. On every face, distinct vertices have distinct outgoing sets restricted to the face, since a shared target bit at a differing coordinate separates them. Counting subsets gives exactly one sink. Along an edge the paper history increases, or stays equal while a disagreement is removed. Where the paper histories differ, the Lean lists use the reverse order. In particular, refusal gives a proper prefix on the smaller side. A terminal test can additionally separate two equal paper histories. Then its heavy side is larger in the Lean order, and the same coordinate argument applies. Hence each respective objective decreases. On the extra $n-m$ coordinates direct edges to zero, giving the product orientation and the same conclusions.

For block ratio $a=16$ or $4$, at most $D=k_0(1+a+\cdots+a^{L-1})$ ordinary blocks are attempted, where $k_0$ is the root count. Blocks at a given depth are disjoint. Since $(a-1)D+k_0=k_0 a^L\le m$, we have $2D+1\le m$ and $D+1<m$ for $L\ge1$. A refusal ends the run, so at most one further outcome is needed. The paper history fits in $m$ bits and is prefix-free for a fixed instance. The Lean list has length below $n$. The complemented paper history padded to $m$ bits or the Lean position in $n$ bits, each followed by its own encoding of the $n$ outmap bits, fits below $4^n$. In either case the rank determines the history, hence the target for that instance. The outmap then determines the vertex, proving injectivity. Each objective is completely unimodal.

### Prediction with more slots inside decoys

Let $T_L=1$ and $T_j=P_j T_{j+1}$ going back toward the root. The [original schedule][timing] uses a constant $P$ everywhere, as does [Lean][leantime]. For an instance starting at depth $j<L$ put $T=T_{j+1}$. At every phase indexed by a sequence of length $p<P_j$ release its own string and partition at $(p+1)T$, and each decoy component of local time $t$ at $pT+t$. For $p\ge P_j$ release **everything in that phase, including all descendants of its decoy**, at $T_j$. At depth $L$ release the string at time one. These are local times. Apply enclosing offsets recursively, with any enclosing late phase overriding the entire subtree. No release time depends on the random values of the paper components.

**Prediction claim.** For each local round $1\le d\le T_j$, fixed query and fixed assignments of all components released strictly before $d$, a function of the query and components released through $d$ predicts both histories and the target of the standalone run. Except with probability at most $(L-j+1)M e^{-\lambda}$, the prediction is exact and at least $\alpha k h_j$ coordinates are persistent. Persistent means that **every completed write covering the coordinate** writes the opposite of the query there.

Here and below a standalone run starts without inherited witnesses. Every coordinate gets a completed write before termination or the first descent. An arbitrary initial vector leaves the same output, since each test before that point inspects newly written coordinates. In particular positive persistence rules out the sink. If the run passes $p<P_j$ phases of this level, at least $(k/2-p)h_j$ coordinates persist, by the [two cases of the paper][persistent]. At a descent there are more than $k/2$ disjoint heavy blocks just written for the first time, each keeping $h_j$ mismatches forever. At a cutoff at least $k/2$ blocks have been discarded, at most $p$ of them light. The heavy discarded blocks are untouched thereafter. The minimum on $k$ makes this at least $\alpha k h_j$ in either column.

At the base the string, and thus also its test, is known through time one. Persistence is binomial $(M,1/2)$. The probability it falls below $M/4$ is at most $e^{-M/8}$ by Hoeffding. Originally $M=kh$ with $k\ge4$, so $M/4=\alpha k h$ and $M/8\ge h/4$. In the modified construction the paper's level-zero block size is $4LH$ and $h_L=2LH$. Thus $M/4=kLH\ge\alpha k h_L$ and $M/8=kLH/2\ge H/(64L)$.

For the inductive step write $d=pT+s$ with $p=\lfloor(d-1)/T\rfloor<P_j$ and $1\le s\le T$. All earlier phases and their complete decoys are known. If the run halts without reaching phase $p+1$ of this level, predict exactly and use the preceding persistence bound. This includes an earlier descent, which never returns.

Otherwise the prefix, active set $W$ of $r$ blocks and selected phase name are determined by strictly earlier information. Conditional on that information, precisely the selected child's components of local time below $s$ have been disclosed in that child. Its through-$s$ data are available to the predictor. The phase string and partition are independent and fresh, even if $s=T$ when they first become available to the predictor. Selection introduces no bias because it only used strictly earlier data. The child's dimension is at most $M$, so the induction failure costs at most $(L-j)M e^{-\lambda}$.

Fix a good child instance, with persistent set $K$ from the standalone child run. Predict an all-heavy phase followed by the predicted child output, retaining the previous vector outside $W$. To justify this, require each phase block to contain at least $h_j$ elements of $K$ where the new phase string disagrees with the query. These bits are unchanged by any completed child write, because the alphabet is binary and persistence forces exactly that same value. Consequently **every** extra phase witness survives. A child refusal caused by its own witnesses remains a refusal, and an accepted write remains accepted. The continuation has exactly the predicted target and both histories, including the eventual terminal test or refusal. This is the [copy argument][copy] applied to a standalone parent. Inherited witnesses higher up are handled when copying that parent into its own enclosing phase. The parent passes precisely $p$ phases, giving the required persistence.

### Probability of preserving every extra witness

In the first column $|K|\ge (16r)h/4=4rh$, so [Lemma 5.5][spread] gives failure at most $r e^{-h/4}$. In the second column let $x=1/(4L)$ and $z=1/(1+x)$. The extra slack comes from the child's slightly larger threshold,

$$
|K|\ge 4r\alpha (L+j+1)H \ge 2(1+x)r h_j .
$$

After cancellation the second inequality is $(8L-1)(L+j+1)\ge(8L+2)(L+j)$, with slack $5L-3j-1>0$ for $j<L$.

Let $Y$ count the required mismatches on one uniform block of $b_j$ positions within $W$. Given the block, the moment $\mathbb E z^Y$ averages a product with factors $(1+z)/2$ on $K$ and $1$ off $K$. Maclaurin's inequality for sampling without replacement, as in the original lemma, gives

$$
\mathbb E z^Y
\le \left(1-\frac{(1-z)|K|}{2r b_j}\right)^{b_j}
\le e^{-(1-z)|K|/(2r)}
\le e^{-x h_j}.
$$

Markov gives $\Pr[Y<h_j]\le (1+x)^{h_j}e^{-x h_j}\le e^{-x^2 h_j/4}\le e^{-H/(64L)}$. Indeed $x-x^2/4-\ln(1+x)$ vanishes at zero and has derivative $x(1-x)/(2(1+x))\ge0$ here. Sum over the $r\le M$ blocks and add the child failure. This proves the claim. There is no union over all slots or all phase names.

### Consequences for algorithms and the exponents

Let $\delta=(L+1)n e^{-\lambda}$. At each address, conditional on the strict past, a wrong simulated answer **or** being the sink has probability at most $\delta$. Padding is public. For fewer than $T_0$ rounds, the [argument of Proposition 6.2][hybrid] gives success at most $(Q+1)\delta$ classically or $(2Q+1)^2\delta$ quantumly for at most $Q$ queries. Classically include the final guess as one more query. Quantumly the simulated pre-round state depends only on earlier data. A parallel round of $q_d$ queries has expected squared mass at most $q_d\delta$ on addresses containing a bad vertex. The root-mean-square norm cost of replacing this round is at most $2\sqrt{q_d\delta}\le2q_d\sqrt\delta$. Sum the hybrid differences and add $\sqrt\delta$ for the simulated final guess using round $R+1\le T_0$. Squaring yields the bound. The proof uses the [paper's fixed positive quantum round sizes][model]. Each oracle can be analyzed with its own answer alphabet.

The [Lean query budgets][budgets] constrain classical trees on legal inputs. A simulated history may be inconsistent. Cut a tree off before any batch that would exceed its query or round budget and return a fixed guess. This leaves every legal execution unchanged. Use a fixed answer string if a prediction is malformed. These conventions give the needed bounds on every simulated path too. An empty classical batch has a known response. A quantum round with no active register has an identity oracle step, so its fixed unitary can be combined with the next step or the final measurement. Such rounds can be left in the round bound with zero contribution to the hybrid error, or removed when counting only queries. Neither operation increases the query count.

Put $A=\ln(n^3(2Q+1)^2)$, and use $Q=\lfloor n^{\log_2 n}\rfloor$ for queries or $Q=\lfloor2^{n^\gamma}\rfloor$ for rounds. Set $\rho=1$ or $\rho=1-\gamma$ respectively. Then $\log_2 A=(1-\rho)N+O(\log N)$. In both families the following choices imply $(2Q+1)^2\delta\le(L+1)/n^2\le1/n$ eventually. Let $D_L=L(L-1)/2$.

* **Same law as the paper.** Keep $h=\lceil4A\rceil$, $L=\lfloor\log_2(n/(4h))/8\rfloor$ and $P=16^L$. Then $L=\rho N/8+O(\log N)$ and $\log_2 T_0=4L^2+3D_L=(11L^2-3L)/2$.
* **Retuned family.** Keep $h$, choose $P=2^L$ and $L=\lfloor\log_2(n/(4h))/5\rfloor$. Then $m=4h\,2^{5L}\le n$, $L=\rho N/5+O(\log N)$ and $\log_2 T_0=L^2+3D_L=(5L^2-3L)/2$.
* **Modified family.** Choose $P=2^L$, $H=\lceil64LA\rceil$ and the largest positive $L$ for which $64L^2H\,2^{3L}\le n$. The left side is increasing. Such $L$ exists eventually since $\rho>0$. Necessarily $L\le N/3$ and $\log_2(64L^2H)=\log_2 A+O(\log N)$ uniformly for $1\le L\le N/3+1$. Applying this to both $L$ and the first infeasible $L+1$ proves $L=\rho N/3+O(\log N)$. Now $\log_2 T_0=L^2+D_L=(3L^2-L)/2$.

These yield the three claimed coefficients. In the query case $T_0\le Q$ eventually since each coefficient is below one. An algorithm exceeding the cap already uses at least $T_0$ queries, and under the cap each nonempty round costs at least one. In the round case only algorithms within the cap are at issue. The [jumping upper bound][upper] on the original paper law has coefficient $1/8$, still larger than $11/128$. The modified family has different depth and witness rules, so this strengthening makes no claim of improving the original upper bound.

### Independent upper check on these same families

The [paper's jumping rule][upper] still reaches the sink. In fact, on the modified family at the **query** parameters it takes at most $2^{(2/9+o(1))N^2}$ steps. For the paper's original instances the corresponding upper coefficient is $3/32$, above the new lower coefficient $11/128$. This checks that the stronger estimates stay compatible even with a more precise count in the upper bound.

Use the paper history, ignoring the extra terminal test. Truncate at the first block test of the first phase passed strictly after its first block. If there is no such phase, keep the whole history. For successive vertices $v,u=t(v)$ with $u$ not a sink, their histories differ because equal histories would give $t(u)=u$. The comparison inequality forces the history to increase, since a decrease would force $t(v)$ to disagree with $u$ somewhere. It must increase **within the retained prefix**. At a truncating test the block was heavy on $v$ and was then permanently set aside. Therefore $u$ agrees with the written block and must pass at that test if it gets that far. Later histories cannot start with the same prefix. This reasoning also applies to arbitrary witnesses with their own creation thresholds.

At depth $j$ there are at most $k_0 a^j$ blocks. Record the number of phases passed at the first block at each depth, with zero for unreached levels, the retained length minus one and a final refusal bit. These data determine the prefix. At each depth, write out the indicated first-block passes. Each remaining ordinary block is heavy until a descent or the given length, unless the last write is refused. Cutoffs and terminal writes follow the public sizes. Thus the distinct prefixes before the sink have at most

$$
2m\prod_{j=0}^{L-1}(1+k_0a^j)\le 2m(2k_0)^L a^{D_L}
$$

codes. The first jump also resets all padding bits, for at most one additional step. For the paper's query family, $k_0=4\cdot 2^{4L}$ and $a=16$, so the logarithm of this count is $6L^2+O(N)$ with $L=N/8+O(\log N)$. For the modified family $k_0=16L\cdot 2^L$ and $a=4$, giving $2L^2+O(N\log N)$ with $L=N/3+O(\log N)$. This upper calculation concerns these instance families only.

## Replay and scope

Run `sh replay.sh` in this directory with Lean 4.34.1 via elan and Python 3.9 or newer. [Trace.lean](Trace.lean) checks the public-tree translations, the two possibilities, persistence of retained bits under deletions and the common-coordinate argument for refusal among arbitrarily many thresholds. [Schedule.lean](Schedule.lean) checks slot arithmetic with strict and inclusive cuts, child sizes, the persistence and spread inequalities, the base count, geometric history capacity and duration exponents. Its last four checks enumerate the bounded codes for the jumping rule and bound the length of any duplicate-free list of such codes. Distinctness along a run and the reconstruction of a prefix are written arguments. [Expected Lean output](expected.log) lists the dependencies. The checks use Std and standalone models. They do not import or rebuild the upstream project, prove the coupling to the source code, or formalize the analytic estimates or quantum hybrid.

[Python replay](check.py) and [its log](check.log) check the conditional counts, one-level cutoff, exact finite moments, boundary cases for the schedule and illustrative feasible dimensions. For the dimension table with $n=2^N$ the script uses the common integer upper bound $3N+2(N^2+2)>A$ to avoid floating-point rounding. The entries give conservative $\log_2 T_0$ values under those choices. Finite optimization is open here. [Replay script](replay.sh).

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/929fc7c84d298361bbc3ee316aa5a402b2b25ab0/v1-audit/168/README.md
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L13-L43
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L50-L60
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L14-L45
[run]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L30-L61
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L78-L96
[leanrun]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction/Runs.lean#L170-L193
[instance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L3-L24
[components]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L136-L161
[shuffle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Construction.lean#L22-L74
[value]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/UniqueSinks.lean#L165-L231
[objective]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L62-L72
[resist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/LowerBounds.lean#L43-L67
[compare]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/sinks.tex#L3-L52
[timing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L71-L109
[leantime]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Prediction.lean#L26-L49
[persistent]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L5-L34
[copy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L36-L55
[spread]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/prediction.tex#L57-L69
[hybrid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L15-L40
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L9-L16
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/closing.tex#L3-L17
[disclosed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/README.md#L49-L55
[values]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Statements.lean#L76-L83
[budgets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/lean/UniqueSink/Definitions.lean#L118-L158
