# Note 181 · Exactly when delay fixes the matrix filter

**[Finding 84][prior] does not invalidate [Theorem 1.1][paper].** The identity map can have a signed matrix representative that fails at every lag if that representative stays fixed. Changing both matrices by powers gives a sharper result than the [earlier factorial delay][old]. Once their rows have stabilized, the only possible discrepancy is a failure of transitivity at the chosen lag. Its worst-case threshold is sharp.

## Why the theorem survives

Lean [requires some bounded realizable filtered pair][small] whenever the shifts are conjugate. The proof starts from nonnegative steps, [builds a transitive pattern][pattern] and [delays a pair supported in that pattern][delaypattern]. It never assumes every matrix for the same map passes. Conversely a passing pair can still have the wrong sign. With $A=B=[1]$, the pair $R=S=[-1]$ passes at every lag. Its negative sign triggers the [separate obstruction test][obstruction].

The [negative search][negative] requires evidence against **all** qualifying bounded pairs, using the [obstruction equivalence][equiv]. The [combined searches][decision] give the [matrix and forbidden-word decisions][main] on [all stated inputs][statement]. The calculation below concerns a given pair. It provides no bound on the original search or on coding radius.

## A sharper test for a given pair

Take nonnegative $A,B$ and a [signed pair][pair] with lag $\ell>0$. Put $N=\max(\dim A,\dim B)\ge1$. If both graphs are empty all tests are vacuous. For arbitrary $a,b\ge0$ let

$$
X=A^aR=RB^a,\qquad Y=B^bS=SA^b,\qquad L=\ell+a+b.
$$

The [products][delay] are $A^L,B^L$. Call their supports $T,U$. Let $\varphi=A^{-k}R$ on the [rational quotients][quotient], with any $k\ge0$. Assume the rows of $X,Y$ belong to the rational row spaces of $B^N,A^N$, respectively. This is automatic for $a,b\ge N$, or for invertible $A,B$ without delay.

**Claim.** [Lean's filter][filter] passes exactly when both $T,U$ are transitive and $\varphi$ meets the [paper's subspace condition][pieces] for some order isomorphism between the pieces. No alignment of $a$ and $b$ separately is needed.

**Identify the pieces.** Assume transitivity. Every cyclic vertex has a loop in $T$ or $U$, since repeating a cycle $L$ times and using transitivity gives a return in $L$ steps. When either endpoint is cyclic, an edge in $T$ is equivalent to reachability in $A^{N!}$. Pad at that endpoint with length-$L$ returns to get a multiple of $N!$. Conversely, pad with length-$N!$ returns to get a multiple of $L$ and use transitivity. The same holds for $B$.

Multiplication by $A$ permutes the piece subspaces, preserving their order. Send a cyclic vertex to a successor on a cycle. The successor returns in $N!-1$ steps. Prepending that return and appending one step transports any reachability relation between cyclic vertices, independent of successor choices. Following a cycle for $N!$ steps gives the identity on pieces. The same path argument sends each piece subspace into its successor's. Equality follows since $A^{N!}$ acts invertibly on each invariant subspace of the quotient. Thus $X$ meets the paper's condition exactly when $\varphi$ does.

**From matrices to subspaces.** Draw alternating arrows for nonzero entries of $X,Y$. If the filter passes, two-step paths give precisely $T,U$. Every cyclic vertex therefore has a reciprocal partner on the other side. Prepending and appending partner arrows transports reachability in both directions by transitivity. This pairs the pieces bijectively, independently of partner choices. If a cyclic vertex reaches $i$ and $X_{ij}\ne0$, its partner reaches $j$ by the same argument. So $X,Y$ take corresponding subspaces into one another. Their products act invertibly on each, proving equality. This direction needs no row assumption.

**From subspaces to matrices.** Suppose $X$ matches pieces by $\iota$. Then $Y$ matches them inversely since $XY=A^L$. The class of vertex $i$ lies in the sum of subspaces for pieces it reaches in $T$. Indeed, every $N$-step walk in $T$ visits a cycle, and $A^L$ acts invertibly on that invariant sum.

Row $i$ of $X$ therefore lies modulo the eventual kernel in the corresponding target sum. It has a representative supported on the vertices reached from those target pieces **and** in the row space of $B^N$. First invert $(B^L)^N$ on that sum, choose a supported representative and multiply back. The stable row space meets the eventual kernel only at zero, since ranks have stabilized. Thus this representative is the actual row. Consequently $X_{ij}\ne0$ requires a route $i\to K$ in $T$ and $\iota K\to j$ in $U$. The reverse statement for $Y$ and the piece order imply $X_{ij}Y_{jh}\ne0$ forces $T_{ih}$, excluding cancellation. Interchange sides to finish.

## The sharp threshold for transitivity

Let $P$ be the least common multiple of the cycle-length gcds of all cyclic strongly connected components of both graphs, with empty lcm one. For $L\ge W=(N-1)^2+1$,

$$
T,U\text{ transitive}\quad\Longleftrightarrow\quad
\text{both graphs are settled at } L\quad\Longleftrightarrow\quad P\mid L.
$$

[Settled][settled] means every positive multiple gives the same support. It implies transitivity, which forces $P\mid L$ by the return argument above.

Suppose $P\mid L$. Any walk of length $qL$, $q\ge1$, meets a cyclic component since $L\ge N$. In the first such component choose a simple cycle of length $d<N$. If none exists there, the whole graph is a directed $N$-cycle in support and the result is immediate. Follow the walk to the component, then go by a shortest route inside it to a vertex $v$ of the chosen cycle. This prefix uses at most $N-d$ edges.

Return inside the component to its entry vertex and resume the original walk. The detour changes length by a multiple of the component gcd $g$. Closed walks at $v$ have gcd $g$, since inserting any component cycle into a round trip gives its length as a difference. Their residues modulo $d$ form a subgroup, so extra returns can make the total length congruent to $L$ modulo $d$. Shorten the suffix from $v$ while keeping its length modulo $d$ by tracking the vertex and residue. There are at most $Nd$ states. The resulting length is at most

$$
N-d+Nd-1 \le W+d-1 \le L+d-1.
$$

It is therefore at most $L$ and can be padded to $L$ at $v$. This proves transitivity by taking $q=2$. Every length-$L$ walk meets a cyclic vertex, now known to admit a length-$L$ return, so extending to any multiple proves settlement.

Hence a [common settled exponent][bound] is at most $(N-1)^2+P$. For a supplied signed pair choose the first multiple of $P$ at least $\max(W,\ell+2N)$ and split the extra delay with both parts at least $N$.

**Sharpness.** For $N\ge2$ take the directed cycle $0\to1\to\cdots\to N-1\to0$ and add $N-1\to1$. Its period is one. A return to zero uses a positive number of $N$-cycles and possibly some $(N-1)$-cycles. At length $(N-1)^2$ the number of $N$-cycles would have to be a positive multiple of $N-1$, already too long. Thus transitivity fails one step below $W$, even with $A=B$, $R=I$, $S=A^{W-1}$ and invertible $A$. Disjoint directed cycles independently force the lcm condition.

[Check](lags.py) · [Output](lags.log). Run `python3 lags.py`. The checker follows Boolean powers until support and lag residue repeat for all 66,066 directed graphs through four vertices, loops allowed. It also tests 2,604 signed pairs with lag counted separately, orders one or two, binary $A,B$, entries $-1,0,1$ in $R,S$, lags one to three and delays zero to three. There were no disagreements in 31,304 cases with stable rows. These are finite checks of a written argument. No new Lean build was run.

[prior]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/levels-and-shifts/Decision.md#L3-L19
[old]: https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/levels-and-shifts/Decision.md#L21-L29
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/intro.tex#L3-L11
[small]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies.lean#L92-L118
[pattern]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies/Patterns.lean#L97-L111
[delaypattern]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies/Patterns.lean#L70-L80
[obstruction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies/Obstructed.lean#L19-L26
[equiv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies.lean#L56-L66
[negative]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm.lean#L32-L53
[decision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Algorithm.lean#L105-L114
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Main.lean#L15-L20
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Statements.lean#L14-L22
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Equivalences.lean#L92-L98
[delay]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Equivalences.lean#L119-L122
[quotient]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/reducible.tex#L5-L7
[filter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Signs/Definitions.lean#L11-L17
[pieces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/algorithm.tex#L9-L16
[settled]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies/Patterns.lean#L15-L25
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/SmallConjugacies/Bounds.lean#L20-L27
