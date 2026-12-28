# Note 166 · How much guessing does the separation need?

**Theorem 1.1 survives this check.** Its two-way machine may loop on rejected inputs. Its small one-way witness may have many accepting paths on one input. Both conventions agree with the [paper][paper] and the [formal statements][statements]. The small witness really needs the second freedom. No other one-way machine close to its size can avoid exponentially many accepting runs.

Here are exact costs for the same languages, with $h\ge2$, $r=2^h-1$ and $t=2^{\max(h-3,0)}$. The last column permits a whole range of ambiguity bounds. Every one gives the displayed minimum, with either a single start or a set of starts.

| Language | Arbitrary ambiguity, set of starts | Arbitrary ambiguity, one start | Unambiguous through subexponential ambiguity |
|---|---:|---:|---:|
| Live on any alphabet containing the four layers | $h$ | $h+1$ | $r$ |
| The source's binary encoding of the four layers | $3h-1$ | $3h$ | $3r-t$ |

The first two columns are the earlier [start-state check][old] and [binary check][prior]. The last column is a further mathematical consequence worked out here. For example, the eight-lane binary language needs 23 states with arbitrary ambiguity and multiple starts, versus 733 with even subexponential ambiguity. These numbers are for **one-way** machines. They do not give the exact two-way deterministic cost or strengthen the separation to every one-way language.

We count accepting state paths of a one-way NFA with no silent steps, as in the [guessing construction][defs]. An empty set of successors is allowed. At length $n$, take the maximum count over words of that length. Below the last column there are fixed words $a,u,b$, with $u$ nonempty, such that $au^kb$ has at least $2^k$ accepting paths for every $k\ge0$. This rules out a bound of $2^{o(n)}$, hence also any polynomial or constant bound. The upper bounds use at most one accepting path.

The last column also survives silent moves if runs count all transition choices. Keep the starts. Replace each letter step by any number of silent steps followed by that letter, and let a state be final if silent steps can reach an old final state. Every accepting run of the resulting machine lifts to an old run by fixing witnesses for the steps and the final suffix. Distinct runs have distinct starts or distinct states immediately after some consumed letter, so their lifts remain distinct. This elimination adds no states and cannot increase the count.

## Why low ambiguity can be removed here

Write $\pi$ for the Boolean matrix product of the letters, $J$ for the all-ones matrix and $D_S$ for the identity restricted to lanes in $S$. The [elementary matrices][elementary] are [products of words][generate]. This gives every $D_S$ and also $J$, by multiplying all the matrices that add one off-diagonal edge to the identity. Each edge survives because the other factors all contain the identity. We have $JJ=J$, and $JAJ$ is $J$ for any nonzero $A$ and zero otherwise.

Work with either the original words or their two-bit encodings. In the latter case $\pi$ is used only on complete pairs, starting at a pair boundary. The [source machine][pairs] rejects every odd length. Trim an arbitrary recognizing machine by removing states on no accepting path. In the binary case each remaining state is reached at only one parity of prefix length. A common accepting suffix would otherwise give an accepted odd length. Call the even states boundary states. In the original alphabet every state is a boundary state.

1. **Uniqueness inside a component.** Two distinct closed paths at the same trim state reading the same word give the exponential family above by independent choices between them with fixed access and exit paths. The repeated word cannot be empty. In the absence of such a pair, any two fixed states in one strongly connected component have at most one internal path per word. Otherwise append one fixed return path. In particular, for two consecutive words and fixed endpoints the state at their cut is unique whenever a path exists.

2. **One component works for every full product.** There is a component supporting an internal boundary-to-boundary path for every word of product $J$. If each component missed one such word, concatenate one missing word per component to make $W$. Then $W^s$ has product $J$ and is accepted, where $s$ is the number of trim states. A path changes components at most $s-1$ times. A whole copy of $W$ stays in one component, contradicting its missing word. Conversely, a complete word of zero product has no boundary-to-boundary path anywhere in the trim graph. Adding an access prefix and accepting suffix would accept a word with a zero factor. In the coded case those two added pieces are both aligned.

3. **Choose a fixed buffer.** In this component, let $M$ consist of the relations on its boundary states induced by internal paths reading words of product $J$. All are nonempty. This is a finite semigroup under relation composition in reading order. Every member has an idempotent power of exponent at least two, by eventual periodicity. Among the idempotents choose a minimal $E$ under $X\le Y$ if $XY=YX=X$. Whenever $F\in M$ satisfies $EF=FE=F$, its positive powers have the same property. Hence an idempotent power $F^m$ with $m\ge2$ equals $E$. Taking $G=F^{m-1}$ gives $FG=GF=E$ and $EG=GE=G$.

4. **Select one endpoint.** Some $p$ has $E(p,p)$. Indeed factor an edge $a\to b$ of $E=E^2$ through $p$, then factor $a\to p$ through $q$. Both $p,q$ are intermediates for $a\to b$ in $E^2$, forcing equality. For each $F$ as above, precisely one $E$-loop $q$ satisfies $F(p,q)$. First factor $E(p,p)$ through $q$ using $FG$. Split $F(p,q)$ through $u$ using $FE$. Since $EG=G$, also $G(u,p)$ holds, so uniqueness in $FG$ gives $u=q$ and $E(q,q)$. Conversely, for any candidate $r$ split $E(r,r)$ through $v$ using $GF$. Then $E(p,v)$ holds by $FG$, so both $v,p$ are intermediates for $F(p,r)$ in $EF$. Thus $v=p$ and $G(r,p)$ holds, forcing $r=q$ by $FG$.

5. **Remove the buffer.** Fix a word $w$ realizing $E$ with product $J$. For every live complete word $x$ the internal relation $A$ of $x$ satisfies $F=EAE\in M$ and $EF=FE=F$. Thus exactly one internal path reads $wxw$ from $p$ to an $E$-loop. Keep the component, start in the set of $E$-successors of $p$, and finish in the set of $E$-predecessors of $E$-loops. Every accepting path on $x$ extends to such a path on $wxw$. Distinct paths give distinct extensions. This machine accepts each live word unambiguously, including the empty word, rejects every complete dead word by step 2 and cannot accept an odd length in the binary case. It uses no extra states. Its new initial and final sets lie at boundaries.

## The exact cost at a boundary

For nonempty subsets $S,T$ take a prefix realizing $D_S$ and a suffix realizing $D_T$. The acceptance matrix is $H_{S,T}=1[S\cap T\ne\varnothing]$. It has rank $r$ over $\mathbb F_2$. For any nonempty selection of distinct rows, an odd number of rows has odd sum on the full column. For an even number, choose an inclusion-minimal selected $S$ and take the column complementary to $S$. All selected rows except $S$ hit that column. It is nonempty since there are at least two selected rows.

In an unambiguous NFA the entry is also the parity of the number of accepting paths. Count prefixes to each cut state and suffixes from it modulo two. The dot product counts complete paths modulo two, so the matrix factors through the boundary states. This requires at least $r$ of them. In the uncoded case the bound is attained by tracking the nonempty set of reachable lanes from the full set, accepting in every state and omitting any transition that would give the empty set.

## The exact extra cost between two bits

The [layer ordering][layers], [pair index][index], [forward rotation][rotate] and [binary construction][mainbits] give $00,01,10,11$ as swap $P$, rotation $R$, add $A$, break $D$. On a subset $S$, $SA$ adds lane 1 if 0 is present, while $SD$ deletes 0. Write permutations as acting on the right.

For an odd cut use the encoding of $D_S$ followed by bit $b$, then bit $c$ followed by the encoding of $D_T$. For layer $L_{bc}$ the entry is $1[SL_{bc}\cap T\ne\varnothing]$. Here $S,T$ range over nonempty subsets. As before, the rank is a lower bound on the number of odd states, disjoint from the boundary states.

Factor this matrix as $B\,\mathrm{diag}(H,H)$. Row $(S,b)$ of $B$ has a one in column $(c,SL_{bc})$ for each $c$ with nonempty successor. The second factor is invertible. Write a vector in the kernel of $B$ as functions $f_0,f_1$ on subsets, set to zero at the empty subset. The equations are

$$
f_0(SP)=f_1(SR),\qquad f_0(SA)=f_1(SD).
$$

Thus $f_1(U)=f_0(Ug)$ for $g=R^{-1}P$. This permutation fixes 1 and cycles all other lanes, including the singleton cycle when $h=2$. It remains to solve $f(SA)=f((SD)g)$ with $f=f_0$.

* On sets containing 1, repeatedly delete 0 and apply $g$. In $h-1$ iterations only 1 remains, and the value stays constant. Taking $S=\{0\}$ first gives $f(\{0,1\})=0$, so all these values are zero.
* If $U$ misses $g(0)$, put $S=Ug^{-1}\cup\{0\}$. Then $(SD)g=U$ and $SA$ contains 1, so $f(U)=0$. If $U$ misses 0, then $UA=U$ and the right side misses $g(0)$, again giving zero.
* The remaining sets $U$ contain both $0,g(0)$ and omit 1. Neither side of the equation ever has this form. Their values are free. There is one such set at $h=2$, where $g(0)=0$, and $2^{h-3}$ for $h\ge3$.

This gives nullity $t$ and rank $2r-t$. For the matching upper bound start with $r$ boundary states as before. On the first bit $b$ guess the second bit $c$ and enter the odd state $(c,SL_{bc})$ whenever the successor is nonempty. It checks $c$ and enters that successor. For each free $U$, merge $(0,U)$ and $(1,Ug^{-1})$ into one state that acts according to the next bit. These columns occur together in precisely the one row $(UP,0)$, and neither occurs with $b=1$. Hence a merge introduces no new choice on any fixed complete pair. No odd state accepts. This unambiguous machine with one start costs exactly $r+(2r-t)$ states.

The argument concerns this particular letter ordering. At $h=2$ the swap and rotation coincide as matrices. The source still has two distinct bit pairs for them and the calculation allows that coincidence.

[Two-way polarity and halting checks](TwoWay.md) examine a separate question about the lower-bound proof itself.

## Reproduction and limits

Run `sh replay.sh` from this folder with Elan, Lean 4.34.1 and Python 3. The script uses fresh build outputs, strict warnings and closed import lists. It checks [31 Lean reports](expected.log) and [finite checks](expected-python.log). The [saved clean run](verified.log) matches the reports.

* [Corner.lean](Corner.lean) and [Selector.lean](Selector.lean) prove the finite relation arguments in steps 3–4 and uniqueness of the two cut states in step 5. They take finite closure, nonemptiness and uniqueness of intermediate states as explicit hypotheses. The automaton argument for these hypotheses, path extraction and trimming is written above.
* [Rank.lean](Rank.lean) proves the odd-column witness for arbitrary finite row selections. [Binary.lean](Binary.lean) proves the full kernel characterization under an explicit inverse-permutation and orbit condition. For this $g$ the cycle is $0,h-1,h-2,\ldots,2$ at $h\ge3$, so every nonfixed lane visits 0 in a positive number of at most $h-1$ inverse steps. The rank factorizations, counts and matching automaton construction are written arguments.
* [check.py](check.py) independently eliminates the actual even and odd matrices over $\mathbb F_2$ for $2\le h\le9$ and verifies every two-step transition count after the proposed merges. It also checks the [machine excerpts and duality examples](TwoWay.md).
* These are independent checks against the pinned source. They do not rebuild the full upstream Mathlib project. No new defect in the published theorem is claimed.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L7-L34
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Statements.lean#L15-L45
[old]: ../../model-quantifiers/Starts.md
[prior]: ../../v1-audit/166/README.md
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L95-L121
[elementary]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Elementary.lean#L16-L33
[generate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Elementary.lean#L62-L87
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Binary.lean#L15-L36
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L45-L51
[mainbits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L80-L108
[index]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Logic/Equiv/Fin/Basic.lean#L330-L344
[rotate]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Logic/Equiv/Fin/Rotate.lean#L68-L71
