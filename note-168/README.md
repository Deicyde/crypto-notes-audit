# Note 168 · Nearly every hard cube fails a geometric test

The [paper reports failures on small cubes with shortened blocks](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/closing.tex#L23-L27). The same obstruction is overwhelmingly likely in the actual distributions used for the query and round lower bounds. It is already visible on eight vertices.

**At $n=2^{22}$, the probability of passing the Holt–Klee condition is less than $2^{-512}$** for the paper's query parameter choice. Except on an event of probability below that bound, at least $2^{2{,}999{,}136}$ individual edge directions would need to be changed to obtain an orientation satisfying the condition. The estimate comes from the independent phase choices in the proof. It is not inferred from a simulation.

[An exact replay](FullInstance.md) also exhibits one such face with the unmodified upstream run procedure at these dimensions. The general derivation is below.

## Why it matters

A generic linear objective on a polytope with the face structure of a cube must have, on every three-dimensional face, three directed paths from source to sink that share no internal vertex. This is the dimension-three case of [Holt–Klee](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/closing.tex#L23-L27). The same necessary condition applies to the nondegenerate P-matrix orientations discussed there.

The lower bound concerns abstract acyclic unique-sink orientations. The [introduction explicitly distinguishes this class](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/intro.tex#L35-L43) from linear programs. The result here quantifies that distinction. In fact, the query and round lower bounds still hold if the distribution is restricted to the constructed failures. The [question about imposing Holt–Klee](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/closing.tex#L25-L27) remains open in the paper. This argument does not answer it.

## The eight vertices

Write $x,y,z$ for the three free bits, with a fixed independent choice of which value to call zero in each coordinate. We will force the target projected to this face to equal

$$
T(x,y,z)=(0,0,x\oplus y).
$$

An edge points out exactly when the corresponding target bit differs from the current one, as in the [orientation definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L52-L60). The source is 111 and the sink is 000. The first step goes to 110, 011 or 101. From either 011 or 101 the only next step is 001. Thus **every path visits 110 or 001**. Two internally disjoint paths exist, for example

$$
111\to011\to001\to000,\qquad
111\to110\to010\to000.
$$

A third is impossible. The [standalone Lean proof](FaceCut.lean) proves this for arbitrary directed walks, including walks longer than needed.

## How the face occurs in the actual construction

Use the [paper's schedules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L51-L60). The top level is $L\ge1$, $P=16^L$, the block size is $b=Ph$ and there are $k=4P$ blocks. The [active dimension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L44-L47) is $m=kb\le n$. Extra coordinates are independent padding. All block indices below start at one.

The [top-level phase names](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L8-L24) record how many blocks were set aside on each previous pass. Fix a consumption $s$ with $0\le s\le P/2$ and one ordered composition of $s$ as a prefix. Use the empty prefix for zero. This leaves $K=k-s$ blocks. We can force this prefix by fixing just the $sb$ removed coordinates. For each prescribed pass, put at least $h$ mismatches in every block before its selected block and zero mismatches in the selected block. They are all removed together. The run never descends, never adds a witness set and never stops early in this prefix.

Call the phase at this point $B$, and the children obtained by appending 1 or 2 to its name $C,D$. They have $K,K-1,K-2$ blocks respectively. Use the current coordinates in increasing order as the paper specifies. The domain of $C$ omits $B_1$. The domain of $D$ omits $B_1,B_2$. The [run instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L33-L49) apply with the stopping threshold still equal to half the original $k$ blocks.

Designate six blocks as special.

| Role | Blocks |
|---|---|
| Toggled by $x$ | $B_1$ |
| Toggled by $y$ | $B_2$, $C_{K-2}$ |
| Always light | $B_K$, $C_{K-1}$, $D_{K-2}$ |

Require the following local conditions.

1. Each pair of special blocks from different phases has intersection smaller than $h/3$.
2. Each other block meets each special block of a different phase in fewer than $b/6$ coordinates.
3. Some coordinate of $B_2\cap C_{K-2}$ has the same secret bit in $B$ and $C$. Use it for $y$.
4. Some coordinate of $B_K\cap C_{K-1}$ has secret bits $0,1,1$ in $B,C,D$ respectively. Use it for $z$. It may be anywhere in the partition of $D$.

Take any coordinate of $B_1$ for $x$. Label $x,y,z$ by disagreement with their $B$ bits. In particular $z$ is the physical bit, because its $B$ bit is zero.

**Feasibility.** Each special block meets at most three special blocks from other phases. In particular $B_1$ is absent from both child domains and $B_2$ is absent from $D$. The shared coordinates of any special block number fewer than $h$. Fix their values arbitrarily except for the free bits. In a toggled block, prescribe exactly $h-1$ mismatches away from its toggle by filling exclusive positions. The two $y$ tests agree on the toggle. In an always-light block match the secret on exclusive positions. Even if all the shared positions disagree, it stays light. The free $z$ belongs only to always-light special blocks. If its $D$ block is ordinary, the following construction keeps that block heavy for both values of $z$.

An ordinary block meets at most three special blocks in other phases, so over $b/2$ of its positions lie outside their union. Every such position occurs in at most three ordinary blocks. A set of $a$ ordinary blocks thus has more than $ab/6\ge ah$ available positions for $a>0$. By Hall's marriage theorem with $h$ copies of each block, assign $h$ distinct positions per block, disjoint across blocks. Set those positions to disagree with the relevant secret. Every ordinary block is now heavy regardless of the remaining bits.

**Running the four cases.** No branch uses a decoy, and no write can be refused. The first light blocks and the final target bit at $z$ are

| $xy$ | First pass | Second pass | Target at $z$ |
|---|---|---|---|
| 00 | $B_1$ | $C_{K-2}$ | 0 from the final reset of the one remaining block |
| 01 | $B_1$ | $C_{K-1}$ | 1 written by $C_{K-1}$ |
| 10 | $B_2$ | $D_{K-2}$ | 1 written somewhere in $D$ |
| 11 | $B_K$ | None | 0 written by $B_K$ |

The $x$ and $y$ targets are always their $B$ bits. This gives precisely $T$ above.

The special blocks occupy at most $6b$ coordinates, counting even the free bits. The distinct heavy witnesses use at most $3kh=12b$ more. Including the prefix, at most $(s+18)b$ coordinates have been reserved. Every assignment to the others gives another copy of the same directed three-face. This yields at least $2^{n-(s+18)b}$ vertex-disjoint faces. Each needs an internal edge changed to make it pass Holt–Klee. Changing edges outside that face cannot suffice.

## Probability for one trial

Condition on all earlier top-level data with consumption below $s$ and the current parent partition, leaving its string random. The child partitions and the three secret strings retain their independent uniform laws. For any intersection of blocks from distinct phases, expose one block and then the independent random block on its domain. For $C,D$ the domains differ, so at most $b$ positions of the exposed block are eligible. The size $X$ of the intersection has a hypergeometric distribution of mean

$$
\mu\le \frac b{K-2}\le \frac{8h}{27}.
$$

Indeed $K-2\ge 7P/2-2\ge27P/8$ for $P\ge16$. For $t\ge0$ we use $\mathbb E[t^X]\le\exp(\mu(t-1))$. To see this, put weight $t$ at marked positions and 1 elsewhere. The expected product for a sample without replacement is at most the corresponding power of the mean weight. Averaging any two weights with their sum fixed can only increase the elementary symmetric sum, as terms involving both weights have nonnegative coefficient. Repeated averaging to equal weights proves the bound, followed by $1+u\le e^u$.

* For a special pair, use $t=9/8$. Since $\ln(9/8)\ge15/128$, the chance of $X\ge h/3$ is at most $\exp(-(5/128-1/27)h)\le e^{-h/512}$. There are at most 15 pairs.
* Against an ordinary block use $t=2$. The chance of $X\ge b/6$ is at most $\exp(8h/27-b\ln(2)/6)\le e^{-Ph/12}$ since $\ln 2\ge2/3$ and $8/27\le P/36$. There are fewer than $18k$ pairs to consider.
* The two candidate intersections for $y,z$ have mean exactly $b/(K-1)\ge h/4$ since their parent blocks lie in the child domain. Conditional on the partitions, each candidate works independently within its intersection, with probabilities $1/2$ and $1/8$ respectively. Use $t=1/2,7/8$ to bound the chances of no candidate by $e^{-h/8}$ and $e^{-h/32}$.

The union bound puts failure probability at most

$$
\delta=15e^{-h/512}+18k e^{-Ph/12}+e^{-h/8}+e^{-h/32}.
$$

No independence between these four tests is assumed.

## Many independent opportunities

For **one fixed** $s\ge1$ there are $2^{s-1}$ ordered compositions. Condition on all earlier data as above. Each composition has its own three phase names. Those triples are disjoint because a sequence of positive parts has at most one prefix of sum $s$. The coordinates can overlap, but the random strings and partitions for the distinct names are independent by the [instance definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/construction.tex#L11-L24). Thus the probability that none of the trials works is at most $\delta^{2^{s-1}}$. We do not assume independence between different values of $s$.

At the [first eligible power of two for the query schedule](FullInstance.md), $n=2^{22}$, $h=2873$, $L=1$, $P=16$, $k=64$, $b=45968$. Here $e^{h/512}>250$ already by the first ten terms at $28/5$. Each of the other three terms in $\delta$ is below $2^{-12}$. Hence $\delta<15/250+3/4096<1/16$. Take $s=8$ for 128 trials, so the failure probability is less than $2^{-512}$. Each success forces at least $2^{2{,}999{,}136}$ disjoint bad faces. [Exact rational checks](counts.py) cover these numerical bounds.

For either asymptotic schedule, $P,h\to\infty$ and $\delta\to0$. At the root alone the probability of at least $2^{n-18b}=2^{n-o(n)}$ disjoint failures tends to one, since $b/n\le1/(4P)$. Alternatively $s=P/2$ gives a bound doubly exponential in $P$ on the chance of seeing no obstruction.

## What happens to the lower bound?

Let $E$ be success of the root construction. Sample from the paper's distribution conditioned on $E$. For any algorithm in the original budget that uses fewer than $P^L$ rounds, its probability of finding the sink is bounded by

$$
\Pr[\text{success}\mid E]\le \frac{L+1}{n^2\Pr(E)}\le \frac1n
$$

for sufficiently large $n$. The numerator uses the [slack in the paper's bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L51-L60), and $\Pr(E)\to1$. This remains true for algorithms designed with knowledge of the conditioned distribution, since the original upper bound applies to every algorithm. Push the conditioned instance law forward to the orientation or the [completely unimodal value function](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000168-unique-sink-query-lower-bound/tex/bound.tex#L62-L72). The paper's asymptotic lower bounds therefore hold on a distribution supported entirely on violations. This is an existence result. It does not assert the same finite-parameter constant after conditioning.

The probability calculation uses the paper's independent components, not the finite seed space of a pseudorandom generator. The explicit replay is a separate check of the construction. The obstruction excludes a generic linear realization of the directed cube with these faces. General reductions from linear programs to abstract cube search remain possible.

## Reproduction

Use `bash check.sh /path/to/crypto-notes` with the upstream checkout pinned at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. With no path the script fetches just two pinned Python files into a temporary directory and checks their SHA-256 digests before importing them. Use CPython 3.14 and Lean 4.34.1 through elan. The full replay used about 1.34 GiB of peak memory here.

* [Face computation](face.py) · [full output](face.log) · [small diagnostic](quick.log) · [instance details](FullInstance.md)
* [Numerical bounds and composition counts](counts.py) · [output](counts.log)
* [Lean cut proof](FaceCut.lean) · [axiom report](FaceCut.log)

The frequency bound, the construction of disjoint faces, and the conditioned lower bound are written mathematical arguments. Lean checks the projected face. The replay checks the upstream code on eight full inputs. We did not rebuild the upstream Lean project.
