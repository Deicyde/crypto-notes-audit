# Note 147 · Three gates can always be frozen on a quarter of the bits

**Theorems 1.1 and 1.2 survive.** The new [Lean theorem](Three.lean#L140-L159) proves that **every three unate Boolean functions on at least $4k$ bits are simultaneously constant on a face with $k$ free bits**. Each function can choose its own signs. Three thresholds on the number of ones show that the guarantee $\lfloor n/4\rfloor$ is exact.

Applied to the paper’s [999-bit parity example][intro], this narrows the size at depth at most four to **14 through 22 gates** with arbitrary signs. The [earlier interval](../../v1-audit/147/README.md#the-999-bit-circuit-at-depth-four) was 12 through 22. The [22-gate optimum with a common orientation](../agreement147/README.md) is a different statement. We also determine the exact maximum number of inputs for $s$ gates at depth at most $s-2$.

## What the source claims

[Theorem 1.2][paper] and [CommonSubcube][formal] require $m>0$, $k\ge\log_2^2(32m)$ and $n\ge10^5mk$. The [subcube][cube] fixes every coordinate outside a single set, with the same fixed values for **all** functions. The source’s [upper obstruction][upper] uses thresholds to partition the $n+1$ possible counts into $m+1$ intervals. At $m=3$ a constant face of dimension $t$ realizes $t+1$ consecutive counts. Hence some triples allow only $t\le\lceil(n+1)/4\rceil-1=\lfloor n/4\rfloor$.

A unate function is monotone when each input is directed toward a chosen preferred value. Every [threshold function][threshold] has this property by choosing signs of weights. The independently checked three-function result removes both size conditions for $m=3$. It says nothing about dropping them for unbounded $m$.

[Theorem 1.1][intro] and [ParityLowerBound][main] concern exact parity at exact depth. The [layer argument][layers] fixes earlier outputs before replacing the current gates by threshold functions on the free bits. The [product estimate][prod] uses this operation repeatedly, with the size condition controlling the last step. Our independent bounds below use small groups of gates, so we can take the number of remaining free bits all the way down to one.

## Why two finite proofs cover all dimensions

Classify every coordinate by the preferred values of the three gates. In class A they all agree. In B, C and D the first, second or third gate respectively dissents. One class has at least $k$ coordinates. Complementing a gate’s **output** reverses all its preferences and preserves constant faces. Thus we can name the large class A. Permute gates as needed.

1. If a second class B has at least $k$ coordinates, take one block of $k$ from A, one of $k$ from B and split the remainder arbitrarily into two blocks of at least $k$ each.
2. Otherwise keep one block from A and fill out B, C and D from A so each has at least $k$ coordinates. Each of the last three blocks contains just A and at most one other type.

[Split.lean](Split.lean) proves these allocation statements. In either arrangement we will free an **entire block**. For each block record settings for the minimum and maximum of each gate. They set all its coordinates against or toward that gate’s preferences. The settings depend only on the signs, regardless of how other blocks are set.

Each entry of the following table lists the three ordered pairs of setting labels, one pair per gate. A shared label gives the very same setting. Labels in different blocks are independent.

| Block | First arrangement | Second arrangement |
|---|---|---|
| 1 | 01, 01, 01 | 01, 01, 01 |
| 2 | 10, 01, 01 | 23, 01, 01 |
| 3 | 01, 23, 45 | 01, 23, 01 |
| 4 | 01, 23, 45 | 01, 01, 23 |

For example, in block 2 of the first arrangement, gate one’s minimum setting is the other two gates’ maximum. In block 2 of the second arrangement, two gates share their settings while the first has a separate pair. Different labels may coincide as actual assignments. Unused labels can be assigned any setting.

For each gate and each tuple of four labels introduce its Boolean output. Hold three labels fixed and vary one block. Each gate’s output at its low label implies its output at every label, which implies the output at its high label. If the block cannot be freed, at least one of the three gates is false at its own low label and true at its own high label.

[Blocks.lean](Blocks.lean) proves these requirements inconsistent for each column of the table. The [first proof](Blocks.lean#L46) uses 29 derived clauses and the [second](Blocks.lean#L398) uses 21. Each is proved by assuming all its literals false and deriving a contradiction from earlier implications. No solver is required to run the proof. [Cube.lean](Cube.lean) uses monotonicity to pass from agreement on the extreme settings to agreement on *every* point of the face. [Three.lean](Three.lean) checks the actual settings, changes of sign, permutation of the gates and extraction of exactly $k$ distinct free coordinates. The statement allows an arbitrary type of coordinates and a list of eligible free positions without repetitions.

## Four gates and the 999-bit test

For four unate functions, $N=\lfloor(22k+1)/3\rfloor$ coordinates suffice for $k$ free bits. If any one function is constant with $4k$ free, use the three-function result inside that face. Otherwise, for each function, fixing **any** $4k$ preferred values forces it to be true. A false point with those values would stay false when those same coordinates vary, giving the excluded face. This argument also applies after complementing an output.

Choose two functions, complementing one so they agree in sign on at least $\lceil N/2\rceil$ coordinates. Use $a$ common preferred coordinates, where $a$ is the smaller of $4k$ and the agreement count. Complete each set of $4k$ with disjoint additional positions. This is possible because

$$
a+2(4k-a)+3k\ \le\ N.
$$

Now use the [two-function bound](../../v1-audit/147/README.md#two-gates-have-a-sharp-common-subcube-bound) on the remaining $3k$ positions. [Costs.lean](Costs.lean) checks the forcing step, this inequality and $2N\le15k$.

For a layer of width $w$, group its gates into triples with zero, one or two left over. When one is left and $w\ge4$, replace the final triple and singleton by the group of four. The resulting factors $B(w)$ are

$$
B(0)=1,\quad B(1)=2,\quad
B(3q)=4^q,\quad B(3q+2)=3\cdot4^q,\quad
B(3q+4)=\tfrac{15}{2}\,4^q.
$$

Compute required dimensions **backwards** from one free bit. For a group of one, two or three use $2k,3k,4k$. For four use the integer $N$ above. Thus the integer requirement is at most the product of the corresponding factors. When applying the restrictions forwards, first substitute all previously fixed coordinates and outputs. The base point in [Common](Three.lean#L5-L9) is existential, so apply the lemma to the restricted functions on the remaining coordinates. Lift the resulting face back by restoring the fixed coordinates.

For parity on at least two bits, the output must be a gate. [Remove irrelevant gates and absorb input-independent constants][digits], then group by longest input path. The output is alone on the last level. Include empty lower levels when necessary. For three lower widths $x,y,z$, we need

$$
n<2B(x)B(y)B(z),
$$

since otherwise one bit could remain free with the output constant. For $x+y+z\le12$ the right side is at most 960. [Lean checks every triple](Costs.lean#L29-L42). With just the one-, two- and three-gate estimates it could be 1,024. This explains why the four-function calculation matters for $n=999$.

The [finite test](check.py) also uses the integer requirement directly. For each ordered width profile it tries every possible position of the four-gate group among its layer’s triples. The largest requirement after choosing the best order is 940, at widths $(1,1,10)$ below the output. In that example start from two bits for the output, work back through two triples to 32 bits, then require 235 bits for the four gates and double twice. This improves the numerical cutoff, with the same conclusion for 999 bits.

## A depth cap two below the size budget

For $s\ge5$ gates at depth at most $s-2$, the largest parity input length is exactly

$$
9\cdot2^{s-4}-1.
$$

With fewer gates the one-at-a-time bound gives $n<2^{s-1}$. With all $s$ gates there are two disjoint pairs within levels or a level with three gates. Two pairs and the remaining singletons give the displayed upper bound. One triple and singletons give $n<4\cdot2^{s-3}$, which is even stronger.

For equality use two ternary digits followed by $s-4$ binary digits of the count, high to low. At a digit of radix $r$ and place value $p$, compare the count less all previous contributions to $p,2p,\ldots,(r-1)p$ in parallel. Subtract $p$ per success at later gates. This is the [source construction][digits] with mixed radices. The last binary comparison gives parity. For $s=4$ at depth two, three gates below the output give $n<8$, and radices 4 and 2 attain seven. The [one-level deficit](../grid147/README.md) has a different equality case.

## Replay and scope

Run `sh replay.sh > run.log` and `cmp run.log verified.log` with Lean 4.34.1 and Python 3.10 or newer. The [script](replay.sh) uses a fresh directory, rejects placeholders and warnings, and checks [23 axiom reports](expected.log) and [twelve finite test lines](check.log). [Full output](verified.log).

The [generator](generate.py) reads [pair.cert](pair.cert) and [star.cert](star.cert), reproduces the checked-in proof text and compares it byte for byte. An external Boolean solver helped find the clauses. The Lean kernel checks the resulting terms directly. In the certificates, `m` selects a monotonicity implication, `c` selects a required change and `r` lists signed literals of a derived clause. Variables are numbered from one in row-major order by function and setting tuple.

The [finite test](check.py) enumerates 4,741,632 triples of monotone truth tables for each relative sign pattern on four bits. Up to symmetry there are five patterns, given by partitions of four among the four classes. Permutations of the functions permute B, C and D, and complementing outputs moves A to any class. It also checks the width products, the conditions for four gates through $k=1000$ and all counts in the depth-$s-2$ examples through $s=14$.

The three-function theorem is fully checked in Lean under the unate definition. The translation from the pinned real-weight definition, the four-function construction, the layer iteration and the exact size-depth conclusion are written arguments with the arithmetic checks identified above. This standalone check uses Std and does not rebuild the upstream development.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L7-L20
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L22-L30
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L42-L48
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Definitions.lean#L35-L39
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Subcube/Optimal.lean#L25-L38
[threshold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Definitions.lean#L20-L31
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Statements.lean#L20-L26
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Layers.lean#L85-L100
[prod]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/lean/ParityThreshold/Parity/Layers.lean#L118-L154
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/parity.tex#L3-L9
