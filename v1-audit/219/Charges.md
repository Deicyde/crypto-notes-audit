# Note 219 · What actually pays for a shared face?

**At the start of one legal fourth round, every common face gives a decrease of less than 8 in the log partition sum if the weights stay fixed. The paper’s step estimate asks for more than $2^{37}$.** This example reaches the first windows of that round with the prescribed choices of smaller potential. Even with the full exception allowance, those windows cannot split. The [paper][step] and [Lean][leanstep] both reduce the weights as well as taking a link. An explicit singleton then earns the required decrease.

[Proposition 2.5 and Theorem 2.6][prop] survive. Below we also derive the proposition without tracking any weights between steps. The factor of two this costs in the step count fits the published length bound, leaving the [diameter exponents][main] unchanged.

## A layer system at the exact length cutoff

Use the [paper's parameters][parameters] with
$r=3$, $d=2^{300}$, $n=27\cdot2^{3000}$, $\rho=1/12288$, $t_0=M(3,d)$. Write $m=2^{107}$. We have $8<\ell=\ln(4/\rho)<12$ and $2^{105}<q=(2d\ell/\rho)^{1/3}<m$. Define $t_i=\lfloor t_{i-1}/(2P+2)\rfloor$. The [length estimate][length] ensures that these widths are positive through round 15. In particular $t_3>4t_4$.

Take 64 disjoint blocks of size $s=n/4608=(8/3)\rho n$. Together they use $n/72$ labels. Write $J_a$ for the complex of all sets of at most $a$ labels from **one** block, including the empty set. Start with the following sequence, where a power means repetition.

$$
J_m^{t_4}\quad J_{d-1}^{t_3-2t_4}\quad J_m^{t_4}\quad
\{\varnothing\}^{t_0-t_3}.
$$

Give each position its own private labels, one at every position except the last, which gets all remaining labels. At each position permit any original face with zero or one of its private labels attached. There are enough labels since $t_0<2^{2655}$. Every maximal face contains a private label, and every untagged face occurs on an interval. This is a [layer system][layers] of rank $d$ using all $n$ labels. We make no claim it is realized by a polyhedron.

For weights $v$ let $\Phi_K(v)=\ln\sum_{S\in K}\prod_{x\in S}v_x$. Denote a weight $H$ on $B$ and zero elsewhere by $H1_B$. The [smallness condition][small] at level $j$ with label set $W$ is $\Phi_K(H1_W)\le\varepsilon Hn$, where $H=q^j/n$ and $K$ is the union of the current layers. A [split][split] on a level sends one part down on the left branch and the complementary part down on the right, each with log partition sum at most $\rho h n$ at the receiving scale $h$ in that window. Up to $4\varepsilon n$ exceptions may stay on both branches.

Start all labels at level 3. Divide each block into three equal parts. In rounds $i=1,2,3$, send all private labels and part $i$ of every block down one level on the left. Assign all other positive-level labels to the right. No exceptions are needed.

- The right window lies wholly in the final run without block labels. Its assigned log partition sums are zero.
- On the left, only $t_0$ or fewer private labels can occur, with proportion below $\rho/9$. At scale $H=q^2/n$ the new block labels cost at most $\ln 64+Hs/3$, by summing the full powersets of the 64 parts. Even adding $Ht_0$ is within $\rho Hn$ since $s/(3n)=8\rho/9$ and $\ln 64/q^2+t_0/n<\rho/9$. Private labels alone pass at either lower scale.
- Each private label loses at least 2 units of [potential][move] on the left. Each block label loses at most 4 on the right. The left wins strictly each time. Taking the link of the empty face gives this prefix as a minor.

Thus in round 4 all block labels are at level 2, private labels are at zero and $\varepsilon=4\rho$. Both windows have underlying complex $J_m$. Their private labels are disjoint, so their common faces are exactly $J_m$.

## Why the step must look at the weights

Put $h=q/n$ and $H=qh$. If one side of the split takes $x\ge(9/8)\rho n$ labels from one block, divide them into $m$ equal bins, discarding the remainder. Choosing at most one per bin gives a lower bound on that window's log partition sum of

$$
m\ln(1+h\lfloor x/m\rfloor)\ \ge
q\frac{(9/8)\rho-m/n}{1+s/n}\ >\ \rho q .
$$

Here $\ln(1+y)\ge y/(1+y)$ and $q<m$. So in total the two sides would leave more than $64(s-2(9/8)\rho n)=(80/3)\rho n$ exceptions. The allowance is $16\rho n$.

Let $K$ be the current union and give all block labels weight $H$, denoting this vector by $v$. Private labels have weight zero. For any common face $T$, even the union $K'$ of the **middle** links has partition sum at least $(1+H)^{s-|T|}/2$. Indeed, use the block containing $T$, or any block if it is empty. The full powerset on the remaining labels gives independent inclusion probability $H/(1+H)$. By Markov's inequality, the mass discarded above size $d-1-|T|$ is at most $sH/(d-m)<1/2$. The full powersets give $Z_K(v)\le64(1+H)^s$, where $Z=\exp\Phi$. Consequently

$$
\Phi_K(v)-\Phi_{K'}(v)\le\ln(2\cdot64)+mH<8.
$$

The paper's [minimum charge][step] is $\rho^4 q/(256\ell)>2^{37}$. To see the actual step work, take one whole block $D$ and $b=\rho^2h/(32\ell)$. The same bin estimate gives $\Phi_{J_m}(b1_D)\ge bs/2$, since $(1-m/s)/(1+s/n)>1/2$. Also $s\ge\rho^2n/4$, so this is a [sharing witness][share]. Choose $T$ to be one label of $D$. Its link can use no other block. The same truncation estimate applied to all the blocks gives
$Z_K(v)\ge32(1+H)^s-63\ge16(1+H)^s$, correcting for the shared empty face and using $(1+H)^s\ge1+sH\ge4$. Thus after subtracting $b1_D$ the decrease is at least

$$
\ln 16+s\ln(1+H)-(s-1)\ln(1+H-b)
\ \ge\ \ln 16+(s-1)b/(1+H)\ >\ bs.
$$

In the last inequality $(1+sH)b\le(1+sm^2/n)m/n<1$. This even covers the full $\Phi_{J_m}(b1_D)\le bs$ in the [link lemma][expansion]. The remaining supported block labels all fit in the exception allowance. There are at least two more window widths in the middle, so the next pair of windows admits a split.

## Independent accounting for all rounds

Return to arbitrary $r,d,n\ge1$. Put $N=5r$, $P=256rN\ell q/\rho^3$. For a positive level $W$ at scale $H=qh$, define a cost from the current union $K$ alone.

$$
G_W(K)=\min_{B\subseteq W}\left(\Phi_K(H1_B)+H|W\setminus B|/4\right).
$$

The minimum is unchanged if we allow any $0\le v\le H1_W$ and charge $(H|W|-\sum_x v_x)/4$. Holding the other coordinates fixed gives the logarithm of a positive affine function plus a linear function. It is concave, so each coordinate can be moved to an endpoint without increasing the objective.

At the start of each round $G_W\le\varepsilon Hn$ by taking $B=W$. It cannot increase on a subcomplex. At every step the excluded labels of a minimizing $B$ therefore number at most $4\varepsilon n$. If that level cannot almost split, [the dichotomy][share] gives a shared set $D\subseteq B$ with $|D|\ge\rho^2 n/4$. Apply the [partition expansion][expansion] to $H1_B=\sigma+\mu$ with $\sigma=b1_D$, $b=\rho^2h/(32\ell)$. Some common face gives a link whose log partition sum at $\mu$ is at most $\Phi_K(H1_B)-b|D|/2$. The penalty rises by only $b|D|/4$. By endpoint minimization the new cost falls by at least $b|D|/4$. The [middle union][middle] is contained in the link. All other levels' costs can only decrease.

Divide each level's cost by its own $Hn$ and sum. The result starts at most $r\varepsilon$, stays nonnegative and drops at least $\rho^4/(512\ell q)$ per step. As $\varepsilon\le N\rho$, this allows at most $2P$ steps. The bound already applies to the link **before** cutting away the windows. Thus with width $\lfloor t/(4P+2)\rfloor$ there is always room for two further windows after a step, just as in the [source induction][induction].

This replaces the window size in Lemma 8.2. Each round costs at most $8P+4$ in length. Since $P>1$ and the [paper bounds][length] $P$ by $2^{6r+44}r^6 d^{1/r}$, raising $16P$ to $5r$ still costs at most $M(r,d)$. Each choice of window retains the original full-weight smallness on the old levels. The [arrival estimate][arrivals] adds only $\rho$ per round, so we may recompute all minima from scratch. The [support estimate][support] is unchanged.

[Run the rational checks](charges.py) with `python3 -I -B charges.py` and compare the [log](charges.log). The large example uses inequalities on counts, without expanding its layers. An independent finite test checks the minimized cost decrease for every nested pair of complexes on three labels, every qualifying subset of a chosen minimizer and four starting weights. It bounds exponentials by rational series. The general proofs here are written arguments.

[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L63-L76
[leanstep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Steps.lean#L75-L101
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/layers.tex#L70-L90
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/intro.tex#L13-L19
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L3-L11
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L104-L111
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/layers.tex#L9-L17
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L31-L36
[move]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L152-L167
[share]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/dichotomy.tex#L56-L63
[expansion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/PartitionFunction.lean#L126-L140
[middle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Minors.lean#L133-L152
[induction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds.lean#L107-L138
[arrivals]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/lean/PolyhedronDiameter/Rounds/Levels.lean#L75-L90
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L121-L133
[small]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000219-polyhedron-diameter-bound/tex/rounds.tex#L13-L25
