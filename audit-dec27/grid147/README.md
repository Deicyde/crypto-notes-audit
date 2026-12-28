# Note 147 · When two gates share a level

**The count is forced. Which gate reports which comparison can change with the input.** This settles the equality case with one fewer level than gates, allowing arbitrary signs. It complements the [binary equality result](../../v1-audit/147/README.md). The [paper’s Theorem 1.1][paper] and its [formal statement][main] survive. This is a written strengthening of the finite comparison, with Lean checks for the key arithmetic.

## Statement and example

Use $s\ge3$ gates at depth at most $s-1$ to compute exact parity of $n=3\cdot 2^{s-2}-1$ bits. This is the [largest possible input count at that budget](../../v1-audit/147/README.md#exact-size-and-the-depth-qualification). The [pinned model][model] allows a gate to read the primary bits, constants and earlier gates, with repetitions. For each [integer threshold gate][gate] combine repeated weights and absorb constants into the threshold. We describe the values on actual executions, up to complementing selected primary inputs once for the whole circuit and up to an output polarity at each gate. Negating a threshold test and compensating on its outgoing wires allows this normalization. The final polarity is chosen for the required parity.

There are $a$ singleton levels, one level with two gates, and $r\ge1$ more singleton levels, where $a+r+2=s$. Put $k=2^r$ and let $w$ count the oriented input ones.

* The first $a$ gates report the high-to-low bits of $u=\lfloor w/(3k)\rfloor$.
* For $v=w-3ku$, the two gates report $[v\ge k]$ and $[v\ge2k]$ in some order. Up to interchanging the gates, the order is fixed, controlled by one bit of $u$, or controlled by one primary bit.
* The last $r$ gates report the high-to-low bits of $w\bmod k$.

The last possibility in the middle bullet is real. Choose one input $e$. The pair

$$g=[v+ke\ge2k],\qquad h=[v-ke\ge k]$$

has $g+h=\lfloor v/k\rfloor$. At $e=0$ the second gate has the lower threshold. At $e=1$ the first does. The raw coefficient of $e$ is $k+1$ at one gate and $1-k$ at the other, while every other raw coefficient is one. No common choice of input complements makes both rows have a single sign. For five inputs this already works with $k=2$ and a final comparison $[w-2(g+h)\ge1]$.

One may also substitute a constant or any preceding bit for $e$. The prefix and tail are the usual successive comparisons, subtracting the corresponding place values as in the [counting construction][digits]. For the tail subtract $3ku+k(g+h)$ before the binary comparisons. Thus all the stated possibilities are attained.

## The two-gate calculation

Consider two unate functions on $3k-1$ variables, $k\ge2$, having no common constant face of dimension $k$. A function is unate if it is monotone in a suitable orientation of its inputs. Put coordinates of agreement of their orientations in $D$ and disagreements in $E$. Complement a gate output if necessary so that $b=|E|\le |D|$. Orient the coordinates so the first gate is increasing and the second increases on $D$ and decreases on $E$.

Take any maximal chain in each class by turning on one bit at a time. This gives a rectangle of $b+1$ rows and $A=3k-b$ columns. Row $i$ has $i$ ones in $E$. Write $p_i,q_i$ for the numbers of initial zero outputs on that row at the two gates. The first cut moves weakly left as $i$ increases and the second moves weakly right.

A constant rectangle on rows $i,\ldots,j$ and $c>0$ consecutive columns gives a constant face of dimension $j-i+c-1$. For each gate its minimum and maximum on that face occur at corners of the rectangle, by the two orientations. Thus $c\le k-(j-i)$. In particular the mixed run in a row has $|p_i-q_i|\le k$. The common initial 00 run and final 11 run across those rows give

$$
\min(p_j,q_i)\le (k-j+i)_+,\qquad A-\max(p_i,q_j)\le(k-j+i)_+,
$$

where the positive part allows the run to be empty. These are [the hypotheses in Grid.lean](Grid.lean#L10-L16).

Put $t=(k-b)_+$. Each row has three runs of length at most $k$, allowing empty runs. Both cuts therefore lie between $t$ and $A-t$. For $b=0$ the three runs all have length $k$.

For $b>0$, taking all rows forces $\min(p_b,q_0)=t$ and $\max(p_0,q_b)=A-t$. Since $A-2t>k$, those extremes cannot occur together on a single row. Exchanging gates and reversing the $E$ chain if necessary gives $p_0=A-t$ and $p_b=t$. Consequently $q_0\ge A-t-k$ and $q_b\le t+k$.

If $b\ge2$, take $i=\lfloor b/2\rfloor$. We have $0<i<b$ and $b-k<i<k$, using $2b<3k$. Both $k-i$ and $k-b+i$ are strictly below $A-t-k$. The 00 bound on rows $0,\ldots,i$ now gives $p_i\le k-i$. The 11 bound on rows $i,\ldots,b$ gives $p_i\ge A-(k-b+i)=2k-i$, a contradiction. [Lean checks both choices of the extreme gate](Grid.lean#L34-L82).

For $b=1$ the [only cut tables](Grid.lean#L84-L94), written as $(p_0,q_0)\to(p_1,q_1)$, are

$$
(2k,k)\to(k-1,2k-1)
\quad\text{or}\quad
(2k-1,k-1)\to(k,2k).
$$

These choices are uniform over the $D$ chains. An adjacent swap in the permutation defining such a chain changes just one vertex per row. The two alternatives differ at two ranks in row zero. In the aligned case $b=0$, reversing the order changes $k\ge2$ ranks. Adjacent swaps connect all permutations. The tables thus describe the entire cube. For the second table complement the exceptional coordinate and swap the two gates to obtain the first. All coordinates are essential at both gates, including the exceptional coordinate.

## Passing from a face to the whole circuit

The [single- and double-gate freezing bounds](../../v1-audit/147/README.md#two-gates-have-a-sharp-common-subcube-bound) leave at least the floor of the dimension divided by two or three respectively. A designated output gate is necessary here. No gate can be dropped because an $(s-1)$-gate circuit would require $n<2^{s-1}$. Hence every gate is on an input-to-output path, and the final level has one gate. Group by [longest path][depth]. Keep a parallel pair together and for now schedule everything else singly in topological order.

The product of the scheduled factors is exactly $n+1$. On a face of dimension $B-1$ with all preceding levels fixed, where $B$ is the product of the remaining factors, the next level cannot be fixed with $B/2$ bits free for a singleton, or $B/3$ for the pair. Otherwise the rest can be frozen with a free bit left, contradicting parity. This works for parity or its complement.

**Singletons.** On such a face a singleton must be a signed majority. Writing $B-1=2m+1$, an accepting input with at most $m$ preferred bits lets us fix just those bits. A rejecting input with at most $m$ opposite bits gives the dual contradiction. In particular all free coordinates have nonzero direct weights.

Start with the first singleton if the prefix is nonempty, orienting inputs to make it increasing. At each succeeding prefix step the preceding bits divide the count into consecutive blocks of length $B$. A face for one block is obtained by leaving any $B-1$ inputs free and fixing the rest with as many ones as the initial count of the block. These faces cover the block.

In the first block, the direct signs of the current singleton agree across coordinates. Otherwise interchange two oppositely signed coordinates between free sets of size $2m+1$, keeping $2m$ in common. Set half the common inputs to their preferred values and all others outside the common set to zero. The two signed majorities disagree on this same input. This includes $m=0$. Normalize the gate polarity to make all direct signs positive. Those signs are independent of the block because contributions from earlier gates are constant on its faces. The gate consequently compares the residual count with $B/2$. Iterating proves the claimed prefix.

**The parallel level.** If $a=0$, apply the two-gate calculation directly and choose the input orientations it supplies. Otherwise each prefix block has length $3k$. On any $3k-1$ free inputs the calculation applies and every direct coefficient there is nonzero. Globally the two rows of signs must coincide except possibly in one coordinate, after complementing a gate output. If each type of relative sign occurred twice we could include all four in a free set, since $3k-1\ge5$.

On the coordinates of agreement the signs must also be uniform relative to the prefix orientation. Use free sets entirely in that class in the first block. The sum of the gates is the ternary digit of the number of preferred bits there. Exchange a positive and a negative coordinate between two such sets and make exactly $k-1$ common coordinates preferred, fixing all other inputs outside the common set to zero. The sums would disagree. Complement both gate outputs if needed so their common signs are positive.

If all signs agree, $g+h=\lfloor v/k\rfloor$ throughout. Within the middle band $k\le v<2k$ the individual gates are fixed as well, for each fixed $u$. Both are increasing on comparable inputs in that band, and their sum is one. The band is connected by single-bit flips since it contains at least two consecutive ranks. In particular a swap of two bits at its bottom rank can be done by first adding the new bit and then removing the old one.

If there is an exceptional bit $e$, consider a face containing it. The local tables allow its contribution to the count to be $e$ or $1-e$. Replace it in the free set by any outside coordinate. To obtain a point on both faces set $e$ equal to that outside coordinate and put $k-1$ ones among the other free inputs. The face excluding $e$ gives the ordinary digit, ruling out $1-e$ on the first face. The table is now determined by which gate has a positive coefficient on $e$. In the middle band every input lies on such a face containing $e$. Indeed the free count is strictly between 0 and $3k-1$ there, so we can include that bit whether it is zero or one. Outside the middle band the two outputs are equal and the order is immaterial.

**Remaining singleton levels.** Again apply the singleton argument to successive blocks of length $B$, starting at $B=k$ and halving. For the first block all free sets work, giving the common direct signs. In a middle ternary band with an exceptional bit, keep it fixed and choose the $B-1$ free positions elsewhere. This still covers every input because the initial count of the block is positive and its final count is strictly below $n$. Thus earlier outputs are fixed on the required faces. This proves the remaining binary digits.

Two disjoint parallel pairs would already give $n<9\cdot2^{s-4}$, impossible. The only remaining way the original depth could be smaller is a triple level. Schedule two of those gates as the pair and the third immediately afterward. On a chain with the prefix fixed to zero, the third gate would have to change from zero to one and back as the residual count goes through $0,k/2,k$. Its direct signs are aligned and it cannot read either parallel gate. This is impossible. Thus the depth really is $s-1$.

## Dependence on the prefix

There is one final restriction in the aligned case. Write $f(u)=1$ when the first gate takes the later cut. Its switch occurs at $w_*=3ku+k+kf(u)$. Write $M>0$ for the sum of the first gate’s normalized direct weights. Its threshold after absorbing earlier gates is $\theta(u)$, affine in the individual bits of $u$. Averaging over all input sets of sizes $w_*-1$ and $w_*$ gives

$$
M(w_*-1)<n\theta(u)\le M w_* .
$$

Both ranks are in the same prefix block. Thus the affine function $n\theta(u)-M(3ku+k)$ lies in $(kMf(u)-M,kMf(u)]$. On a square of prefix bits the two diagonal sums of this affine function coincide. The corresponding sums of $f$ must then be equal, since distinct integer sums would separate their intervals by at least $2M$ between upper endpoints. The open lower end matters for $k=2$. [Digit.lean](Digit.lean#L38-L58) checks this integer comparison.

Therefore the change in $f$ on flipping any one prefix bit from zero to one is independent of the remaining bits, by moving along adjacent squares. If any change is nonzero it forces $f$ to be that bit or its complement everywhere. Otherwise $f$ is constant.

## Checks and limits

Run `sh replay.sh` here with Lean 4.34.1 and Python 3.10 or later. The two Std files check the grid inequalities, the [conditional swap identity](Digit.lean#L7-L36) and the diagonal-sum test. See the [eight axiom reports](expected.log) and [replayed output](verified.log).

[check.py](check.py) enumerates all 7,581 monotone truth tables on five inputs, then all 57,471,561 ordered pairs per relative orientation after symmetry reduction. It tests all 80 two-dimensional faces. Exactly two pairs survive in each of the aligned and one-disagreement cases, and none with two disagreements. It also checks every Boolean selector through four prefix bits and every feasible count and exceptional bit for prefix lengths zero through four and tail lengths one through five. [Finite output](check.log).

The translation from unate functions to the grid, the circuit classification, the averaging step and general realizability are written proofs. The replay does not import the upstream project. The classification concerns exact parity at this boundary. It does not determine the optimum for general lengths, classify every set of numerical weights or constrain a gate on unreachable argument patterns.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L20-L25
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L17-L59
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Definitions.lean#L35-L47
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/parity.tex#L3-L9
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L7-L18
[gate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L101-L125
