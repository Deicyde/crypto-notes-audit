# Note 217 · What if the output cannot read every input directly?

**The printed parity bounds survive pruning.** The formal proof can count an entry obtained by replacing incoming gate values at the output by zeros while retaining its direct inputs. One can discard that entry and every gate outside the output's actual predecessors. This verifies the central claim of the [earlier review](../../v1-audit/217/Layers.md) on the pinned circuit definitions.

The choice of wiring does matter for sharper claims. In the shared-orientation subclass from that review, let $n\ge4$, $p=\lceil n/2\rceil$, $q=\lfloor n/2\rfloor$. Suppose exactly $r$ input bits have **no direct wire into the output gate**. The separate minima are

| Cost | Minimum |
|---|---|
| Bottom gates | $q+\min(r,p)$ |
| Total gates | $1+q+\min(r,p)$ |
| Wires into gates | $n(q+1)+q+r$ |

For four inputs and no direct wires this gives five gates or eighteen wires. Every five-gate realization in the subclass needs at least twenty wires. A seven-gate realization uses eighteen. The two optimizations can pick different circuits.

These formulas are a stress test under an additional monotonicity assumption. The paper allows arbitrary signs. The general comparison below uses no such assumption. No new defect is assigned.

## Unrestricted comparison

The [paper][paper] expressly permits the output threshold to read both the original bits and the bottom gates. Its Corollary 4.1 covers parity and its negation. The [formal statements][bounds] retain both at that step and specialize to exact parity for the circuit result. The [predicate][model] uses depth **at most** two. In the [shared model][circuit], `C.wires` counts each gate argument, including repetitions and constants. Selecting the output itself costs no wire. A constant or single input cannot compute parity here, so the selected output is a gate.

The [upstream proof][count] uses [an array indexed by every gate][extract]. The check [Prune.lean.in](Prune.lean.in) leaves every actual predecessor in place and replaces all other entries by false. It proves that the output is absent from the retained set, the retained gates read no gates, the same top layer evaluates correctly, and a change in a retained entry when only $i$ varies requires both an input wire from $i$ and a wire into the output. A surviving entry is a threshold by [substitution][subst] and a discarded entry is constant. This preserves every hypothesis of Corollary 4.1. Different sensitive pairs $(i,g)$ require different input arguments. The argument never charges a predecessor-to-output wire as an input wire.

For the further thinning in [Layers.md](../../v1-audit/217/Layers.md), write the top score as an affine term plus weighted predecessor outputs. With $y$ the other bits, put $D_i f(y)=f(1,y)-f(0,y)$. The score difference has strictly opposite signs at adjacent $y$ because the false score is strictly below threshold, even when the true score equals it. For each $i$, a basis of the predecessor differences modulo constants must therefore change on every edge, in the sense that at least one basis member changes. One of that member's two restrictions then changes. Applying the [edge bound][edge] to the two restrictions per basis member in dimension $n-1$ gives

$$
\#\text{basis members}\ \ge\ \frac{n-1}{98\lceil\log_2(n-1)\rceil}
\ \ge\ \frac{n-1}{98\lceil\log_2 n\rceil}.
$$

This uses $49$ from [Theorem 1.1(b)][main] and the same factor of two as the [formal square argument][square]. The basis can be different for each $i$. It need not give one common smaller circuit, and dropping constant differences can erase a physical identity gate. The calculations below count actual gates.

## Shared orientation and the gate minimum

Assume that one choice of input complements, followed by individual complements of bottom functions, makes the relevant bottom functions monotone increasing. Absorb these changes into the thresholds and normalize the output to ordinary odd parity. Complementing a threshold function is possible on the finite domain by moving its cut slightly and negating the score. This costs no extra wires or gates.

Combine repeated occurrences of each source in the top score. Count distinct physical predecessor gates with nonzero resulting coefficient, omitting constants. Call their number $m$. Ignored gates can only raise costs. For the direct input coefficients let $a,b,c$ be the counts of positive, negative and zero values in this normalized representation. Then $a+b+c=n$ and $c\ge r$. A direct wire with zero net coefficient is still physically present.

The minimum $m$ for the specified **sign counts**, with magnitudes free, is

$$
c+\min(a,q)+\min(b,p).
$$

A maximal increasing chain of the cube flips every bit once, with $p$ parity rises and $q$ falls. Assign as many positive bits as possible to falls and negative bits to rises. These requests concern disjoint slots, so both maxima can be met together. Each wrong sign and every zero forces some bottom gate to rise with a coefficient of the needed sign. Each monotone gate rises at most once.

For equality let $u,v,w$ count the set bits in the three groups and $s=u+v+w$. Use direct score $u-v$.

* If $a\ge q$, add $2v+w-2\sum_{j=1}^q [s\ge2j]$. The corrections use $b+c$ identity gates.
* Otherwise, if $b\ge p$, add $-2u-w+2\sum_{j=1}^p [s\ge2j-1]$. The corrections use $a+c$ identity gates.
* In both cases the result is $s\bmod 2$, so cut at one. In the remaining case use all $n$ gates $[s\ge j]$. Multiply their alternating sum, starting positive, by $2n+2$, add $u-v$, and cut at $n+1$.

Minimizing with $c\ge r$ gives $q+\min(r,p)$, attained with $c=r$, $a=n-r$, $b=0$. With no direct wires every chain needs $n$ rises. At equality precisely one gate rises per step. Swapping neighboring steps leaves the same two gates rising across their square, in the same order because the required signs are opposite. Adjacent swaps connect all chain orders. Hence the gate rising at position $j$ is independent of the chain, so its function is $[s\ge j]$. Each needs all $n$ input wires. This explains the $n^2+n$ wire cost at the no-direct gate minimum.

## Wire minimum

An upper bound follows from the score $s-2\sum_{j=1}^{q}[s\ge2j]$. Route the $r$ missing direct inputs through separate bottom identity gates. The three costs are $nq+r$ inputs into bottom gates, $n-r$ inputs into the output, and $q+r$ gates into the output.

For the lower bound, fix $i$. On any maximal increasing chain of the other bits, $D_i f$ is the indicator of an interval, possibly empty. The pairs $(f(0,y),f(1,y))$ can only progress through $00,01,11$. Thus there are at most two toggles, even with zero sentinels at both ends. The score difference alternates strictly in sign, starting positive. Its $n-1$ internal transitions require at least $q$ predecessor gates depending on $i$. If $i$ is missing, the direct coefficient vanishes and both sentinel transitions also need a toggle, so there are at least $q+1$ such gates.

Call a missing bit **tight** when exactly $q+1$ of the counted gates depend on it. Let $t$ be the number of tight bits. There are at least $n(q+1)+(r-t)$ wires sourced by inputs. To prove the table it remains to show $m\ge q+t$, since each counted gate needs a separate output argument. For $t\le p$ the gate bound already suffices.

### Endpoint argument for $t>p$

A positive gate is private to $i$ at the start if setting $i$ alone makes it rise from zero and no other singleton does. A negative gate is private to $i$ at the end if it rises when $i$ is set last and no other bit can cause such a last rise. Privacy at one end does not require a gate to ignore other bits.

For **odd** $n=2q+1$, a tight bit needs all $2(q+1)$ available toggles on every chain including sentinels, one per transition. The unique gate active in $D_i$ at the start is positive. If another singleton $j$ also makes it rise, begin with $j$. Its difference disappears, and a second toggle is needed on that step to reach a negative score difference. This is impossible. Thus there are $t$ private positive gates. Put $q$ missing bits on parity falls along a full chain to force $q$ distinct negative gates.

For **even** $n=2q$, each tight $i$ has just one spare toggle beyond the $2q+1$ required transitions. We show that $i$ has a private gate at one end or the other.

1. Suppose neither end is private. The signs of the endpoint score differences give a positive gate $P$ rising at singleton $i$ and a negative gate $N$ rising when $i$ is last. Choose a different singleton $j$ making $P$ rise and a different possible last bit $k$ making $N$ rise. If $j\ne k$, start the chain of other bits with $j$ and end with $k$. The first two transitions, including the sentinel, consume at least three toggles. Indeed, if only $P$ is active initially it disappears upon setting $j$, and another gate must turn on for a negative difference. If there are several initially, the first transition already used two. The dual argument holds at the end with $N$. These pairs of transitions are disjoint for $n\ge4$, exceeding the one spare toggle. Thus the only possible other singleton for $P$ and other last bit for $N$ is one common $j$.
2. With $j=0$, $N$ is constant zero. With $j=1$, $P$ is constant one. In either slice the other $q$ gates on $i$ must supply $2q$ transitions including sentinels. Each must have a nonempty difference interval on every chain and there is exactly one toggle per step. In the first slice only $P$ is active at the start. In the second only $N$ is active at the end.
3. Each of the $q-1$ remaining gates has an internal difference toggle in the first slice. Its difference must depend on **every** other free bit $\ell$ besides $i$. If it ignored $\ell$, translate a toggling edge across $\ell$. The gate gives the same unique toggle there, but the required sign is reversed. The edge cannot itself be in the ignored direction. Also none of these $q-1$ gates rises at singleton $\ell$. Otherwise in the first slice a chain beginning with $\ell$ would see an initially inactive difference and then a constant-one gate, missing its interval. Dually none rises when $\ell$ is last, by ending a chain with $\ell$ in the second slice.
4. Choose a tight $\ell$ outside $i,j$, possible since $t>q\ge2$. Its $q+1$ gates already include those $q-1$. It still needs distinct positive and negative endpoint gates. Neither can be $P$ or $N$ by step 1 and their signs. Thus $P,N$ both ignore $\ell$. By the translation argument, $D_i P$ in the first slice and $D_i N$ in the second must be constant, hence one by their endpoints. Together with step 2 this gives $P=i\lor j$ and $N=i\land j$ as functions of the bits. Now put $j$ second on the chain of other bits. The score difference must go from negative to positive. Losing $P$ and gaining $N$ both push it downward, so a third toggle is necessary. This exceeds the one spare toggle.

Assign each tight bit to one private endpoint gate, with $A$ the bits assigned positives and $B$ those assigned negatives. Write $\alpha=|A|$, $\beta=|B|$. All gates assigned at one end are distinct. We need additional gates as well.

For positives, put all of $A$ first if $\alpha$ is even. All its designated gates have then risen. Fill as many remaining parity rises as possible with $B$. If $\alpha$ is odd and $B$ nonempty, put one bit of $B$ first and then all of $A$. This first rise needs a positive gate outside the designated ones by privacy. The remaining rises can again be filled from $B$ as far as possible. If $B$ is empty, the designated gates suffice for this count. Reversing the chain argument counts negatives, placing $B$ last or just before a final bit of $A$. Thus the counts are at least

$$
\alpha+\min(\beta,q-\lfloor\alpha/2\rfloor),\qquad
\beta+\min(\alpha,q-\lfloor\beta/2\rfloor).
$$

For $q\le\alpha+\beta=t\le 2q$ their sum is at least $q+t$. This closes the wire lower bound.

## Replay and limits

Run `sh replay.sh /path/to/crypto-notes` with the [pinned source][main], Python 3.10+ and Lean 4.34.1 through Elan. [The runner](replay.sh) checks the pin and relevant tracked files, uses [extract.py](extract.py) to copy the [circuit][circuit], [evaluation][eval] and [layer][extract] definitions into a temporary Std module with the Boolean vertex abbreviation, and compares all 19 axiom reports to [expected.log](expected.log). It also compares the [Python tests](check.py) to [expected-python.log](expected-python.log).

[Counts.lean](Counts.lean) proves the interval toggle bound, arithmetic of the score constructions, conditional counting inequalities and the contradictory sign requirements for a translated unique toggle. The chain, endpoint and basis arguments above are mathematical proofs by hand. The replay does not import the upstream Mathlib project or formalize the complete sharp bounds. The finite checks cover sign counts and constructions at $4\le n\le10$. At four bits they also enumerate every signed triple of nonempty monotone derivative masks with repetition for one fixed direction. Of 1,353,400 triples, 42 pass the necessary vertex and edge sign tests and all 42 have a private endpoint. These tests do not decide joint feasibility of the coefficients.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/parity.tex#L3-L17
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/tex/intro.tex#L11-L23
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Definitions.lean#L51-L62
[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Statements.lean#L46-L63
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity.lean#L18-L25
[square]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity.lean#L35-L70
[extract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity/GatesAndWires.lean#L15-L42
[subst]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity/GatesAndWires.lean#L63-L81
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000217-hypercube-slicing-lower-bound/lean/HypercubeSlicing/Parity/GatesAndWires.lean#L83-L105
[circuit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L9-L64
[eval]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Basic.lean#L13-L50
