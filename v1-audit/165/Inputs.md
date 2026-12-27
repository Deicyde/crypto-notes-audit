# Note 165 · A one-state gap on valid automata

**The natural problem remains hard even when the smallest automaton equivalent to a completion has either the requested number of states or just one more.** On these inputs one known edit to a transition destination always makes the answer yes. Every completion is strongly connected and has a letter taking every state to the unique accepting state. The table lists five distinct letters per state, uses all letters and is sorted by source and letter.

We also checked the kind of reduction. The [paper][intro] cites completeness using [deterministic addition RAMs][paper]. The [Lean overview][overview] explicitly limits its own hardness result to word-RAM reductions. Merely simulating a word RAM by a *nondeterministic* addition RAM would lose the determinism required here. We give a deterministic addition-only construction. Together with the proved membership, it gives **NLIN-completeness under the paper's reductions for the precise input format formalized in Lean**.

This strengthens the [valid-input result](../../note-165/README.md) and [finding 19](Automata.md). It does not identify an error in the [formal natural-problem statement][natural]. The [verifier issue](Width.md) concerns a different step. All claims below concern the listed-transition encoding, with alphabet size part of the input.

## What the reduction must preserve

Take any language in NLIN. By the [class equivalence][classes] and [local check construction][checks], it has a fixed term and fixed integer parameters. The [upstream argument][reduction] produces a list of $S$ equations

$$
 f_i(u_i)=v_i,\qquad 0\le i<S.
$$

There are $S$ names, numbered from zero. The first $D$ have prescribed values $0,\ldots,D-1$. The other names may take any of those values. Each distinct function symbol stands for a single function on these $D$ values. The equations are [solvable][equations] precisely on yes inputs. We retain these equations and replace the final step encoding them as transitions. Here $2\le D\le S$.

For a table where all states are reachable by prescribed arcs, a reduction to at most $k$ states is equivalent to a coloring with at most $k$ colors such that

* each color has constant acceptance status, and
* for each color and letter, all prescribed transitions with that source color and letter lead to a common color.

For necessity use [the reachable-state argument][merge]. For sufficiency use only colors that occur, fill each missing transition by any state of the required destination color, and choose any color if there is no requirement. The resulting quotient accepts the same language, by induction on words. It can be padded to the requested size as [the definition][format] permits.

## The five entries per state

Use $k=D+1$. Number the states consecutively in the order below, starting with the sole accepting state 0. The start is $D$. The number of states is $N=1+3D+2S$. Denote the physical state for name $u$ by $N_u$. The symbols $a,b,c$, the $B_i$, the $F_f$ for distinct functions, and three identity letters are all different.

| States | Prescribed entries before adding two common rules |
|---|---|
| 0 | Three identity loops |
| Anchors $j=1,\ldots,D$ | $a$ fixes $j$, $b$ goes to $j-1$, one identity loop |
| First bank $T_i$, $0\le i<D$ | $c$ goes to the next $T$ cyclically, $B_i$ goes to anchor $i+1$. At $i=0$ use $a$ to anchor 1, elsewhere an identity loop. |
| Second bank $G_i$, $0\le i<D$ | As for the first bank, advancing among the $G$ states and sending $B_i$ to $N_i$ |
| All $S$ name states $N_u$ | Three identity loops |
| Equation states $E_i$, $0\le i<S$ | $a$ goes to $N_{u_i}$, $F_{f_i}$ goes to $N_{v_i}$, one identity loop |

At **every** state add the same reset letter to 0 and a letter unique to that state pointing to the next physical state in cyclic order. This last cycle forces reachability from every state in every completion. The reset letter is defined everywhere. Neither kind of added entry can give inconsistent colors.

### Why the optimum is exactly $k$ or $k+1$

The states $0,1,\ldots,D$ need different colors. For $j<j'$ in this range, the word consisting of $j$ copies of $b$ distinguishes them, including the empty word for $j=0$. Name their colors after the states. Under budget $k$ every rejecting state has a positive anchor color and $a$ acts as the identity there.

The $a$ entries force $T_0,G_0$ to have color 1. Their $c$ transitions force $T_i,G_i$ to have equal colors for each $i$. Then $B_i$ forces $N_i$ to have color $i+1$. Read the value of each name as its color minus one. Each equation state has the color of its argument, by $a$. Equal arguments to the same function must therefore give equal output values. This defines the needed functions wherever queried, with arbitrary values elsewhere.

Conversely any solution supplies the name colors. Give equation states their arguments' colors and put both banks in color 1. The table meets both coloring requirements.

**One additional color always suffices.** Keep the anchors fixed. Use color 1 for the entire first bank, all names and all equation states. Use the extra color for the entire second bank. The two $B_i$ entries now act on different colors, all function letters have output color 1, and $a$ may send the extra color to 1. Thus an unsolvable system has optimum exactly $k+1$.

**One known edit also suffices.** Change only the destination of the $a$ entry of $G_0$ from 1 to 2. The extra color in the last paragraph can now be replaced by anchor color 2. No other $a$ entry in that bank is specified. This edit preserves the promise on the format. It gives a known yes neighbor for every no output, without learning whether the equations are solvable.

## Can an addition RAM actually print the table?

The [instruction set][instructions] has addition and equality tests, with no subtraction, order test, multiplication, quotient or remainder. The [reduction definition][reduces] bounds all numbers as well as time by a fixed multiple of the input length $n$. We describe one fixed program per source language.

1. **Get the size.** With the fixed $B$ from the [upstream reduction][reduction], compute $Bn$ by a fixed number of additions. Scan from 1 through $Bn$, maintaining the next integer $r$ and square $r^2$, initially both 1. Whenever the counter equals the square, add $r$ to the square, increment $r$, then add the new $r$ to the square. At the end $r=\lfloor\sqrt{Bn}\rfloor+1$. Compute $D=4(r^2+r)+1$ by addition. In particular $Bn<r^2\le 4Bn$ since $Bn\ge1$, so every value here is $O(n)$.
2. **Enumerate the copies.** Let $e$ be the length of the [fixed equation list][template]. The [numbering rule][scheme] has $S=(2e+2)D$. Unroll the $2e+2$ outer cases, using the first equation for the fallback cases. Each case runs one counter $i=0,\ldots,D-1$. Unknown names are $i$ plus a fixed multiple of $D$. Renumber shared function symbols once and give each private symbol its own interval of $D$ letters. This preserves exactly the equality of function names. All symbols occur. With $F$ such letters, the alphabet size is $N+D+F+7$ and $F\le S$.
3. **Evaluate the [known atoms][known].** As $i$ increases, maintain remainders modulo $n,Kn,r^2,2$ by increment and reset at equality. Read the input using the first of these counters. A fixed constant modulo $D$ can be computed by a fixed number of such increments. For each [digit table][digits] with base $p=2r$ or $2r+1$, keep the remainder, the full quotient and the residue of their sum modulo $p$. Increment the sum and the remainder cyclically, and on a carry increment the quotient and the sum once more. The sum update works even if the quotient exceeds the base. All counters start at zero in each outer case and advance a bounded amount per copy.
4. **Write the output.** Its [word format][format] is the six-word header $[k,N,N+D+F+7,D,1,0]$ followed by $5N$ triples. Copy the input to the $n$ cells beginning at address $6+15N$ before overwriting the first cells. Emit rows in order with $a,b,c$ numbered first, followed by function letters, bank letters, identities, reset and cycle letters. The order inside each row is fixed by its type. The only wraparounds require equality and assignment. All output entries are strictly smaller than the output length, as [required][input]. Put that length in register zero and halt.

There are constantly many linear scans and only fixed work per visited index. All registers, addresses and stored values stay $O(n)$, including after halting because the halted configuration is stationary. This proves the deterministic reduction on **both** yes and no inputs.

## Consequences and limits

The original language belongs to NLIN by [membership][member] and [the class equivalence][classes]. The same holds for [rejecting invalid accepting IDs](../../verifier-width/Automata.md). Both languages agree on every output here. Thus each is NLIN-complete. Any total language agreeing on just the promised instances inherits hardness, and hence [the deterministic lower bound][hard]. Even a solver required to be correct and fast only on those instances would compose with this reduction, since the [time transfer][transfer] needs the solver's guarantee only on actual outputs. No claim of membership is made for arbitrary answers off the promise.

The proof assumes the cited upstream lemmas and does not identify the encoding with every historical version of the problem. This is a **written reduction**. We did not formalize a new RAM compiler theorem in Lean.

## Independent checks

[OneGap.lean](OneGap.lean) proves the coloring equivalence for arbitrary finite systems after the anchor colors have been named, using values $1,\ldots,D$ in place of $0,\ldots,D-1$. It also proves feasibility with one extra color or the edited destination. The functions on colors are constrained at the prescribed entries only. Their values elsewhere can be chosen freely inside the budget. Anchor distinguishability, the passage between tables and colors, the input layout and the running-time argument are written proofs. The [Lean log](OneGap.log) records dependencies.

The [addition program generator and interpreter](addition_rows.py) unroll fixed template data before seeing the input. The interpreter allows only constants, addition, load, store, equality branches and halt. It compares every emitted word against a direct mathematical writer on 14 runs with two templates, including the constant-zero template and a separate one exercising the remaining atom forms. See the [instruction log](addition_rows.log).

The [partition search](quotient_gap.py) tests 5,848 ordered systems of two or three equations with two or three constants and one or two used functions. It independently enumerates value assignments and searches for a legal coloring by propagating equal destinations. It checks the extra-color construction and the one-word edit on every system. The [counts](quotient_gap.log) include both answers. These tests exercise finite instances of the proof.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false OneGap.lean | diff -u OneGap.log -
python3 -B addition_rows.py | diff -u addition_rows.log -
python3 -B quotient_gap.py | diff -u quotient_gap.log -
~~~

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L17-L20
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/grandjean.tex#L3-L11
[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/README.md#L49-L54
[natural]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L25-L32
[classes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Grandjean.lean#L18-L19
[checks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Grandjean/OnAdditionRAM.lean#L67-L74
[reduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata.lean#L112-L139
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Equations.lean#L14-L29
[merge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Merging.lean#L46-L79
[format]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L164-L183
[instructions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L69-L116
[reduces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L120-L149
[template]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata.lean#L19-L29
[scheme]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Scheme.lean#L31-L64
[known]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata.lean#L31-L40
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata/Gadgets.lean#L19-L33
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L25-L31
[member]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Automata.lean#L146-L149
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Grandjean.lean#L33-L39
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Grandjean.lean#L21-L31
