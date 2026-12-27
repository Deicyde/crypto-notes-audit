# Note 166 · How much does a single start cost after binary encoding?

**The binary separation survives the change of convention in [#80][old] even at the same state budget.** For every $h\ge2$, the exact language of the [two-bit construction][pairs] on $h$ lanes needs $3h-1$ one-way nondeterministic states with an arbitrary initial set and $3h$ with one initial state. The upstream machine uses $3h$ with an arbitrary initial set. It can afford a fresh start because two of its states perform the same job. No claim of minimality in the [paper][paper] or [Lean statement][statement] is false.

This is for the unpadded binary language, including rejection of **all odd lengths**, with no markers. Silent transitions are allowed. The [published proof][main] needs agreement only on the encoded even inputs for the *deterministic* lower bound. Our exact one-way count uses the stronger language specification of the actual witness.

## Separate the two cuts

Trim states that lie on no accepting run. Every remaining state is reached at just one parity of input length. Otherwise appending any accepting suffix from it would accept an odd word. Silent steps preserve parity. Thus we can count states at pair boundaries and states halfway through pairs separately.

* **Even cut.** Read a pair as one symbol, composing the two steps with silent moves allowed. This yields an automaton on the even states for the original four symbols. It retains the initial set, with silent moves still available. By the [selector argument][old] this takes at least $h$ states, or $h+1$ with one start. In brief, words $t_i$ selecting just lane $i$ exist by breaking all other lanes. Each $t_it_i$ accepts, while $t_it_j$ rejects for distinct indices. If exactly $h$ states suffice, the $h$ distinct middle states exhaust the machine. Each $t_i$ can start successfully only from its own middle state, so every one must be initial.
* **Odd cut.** Put row $(b,i)$ after the encoding of $t_i$ followed by bit $b$. Put column $(c,j)$ before bit $c$ followed by the encoding of $t_j$. Joining them is accepted exactly when the matrix of $bc$ has edge $i\to j$. For each odd state take all rows that can reach it and all columns that can finish from it. Their Cartesian product is an all-one rectangle. Together these rectangles cover every one of the test matrix. This conclusion applies to arbitrary nondeterministic machines, including ones with silent transitions, without assuming they remember a bit.

Conversely, any cover by $r$ rectangles gives a machine with $h+r$ states. Start and finish on all $h$ lane states. From lane $i$ on bit $b$, choose any rectangle containing the row. From that rectangle on $c$, move to any lane $j$ whose column it contains. These two steps realize exactly the original matrix, so induction on pairs gives the entire language. For a single start, add one accepting state with the union of the old starts' outgoing transitions and no incoming edges. This also handles the empty word without silent moves.

## The actual numbering

By [the ordering in Main.lean][layers], [the pair index][index] and [the forward rotation][rotate], the four blocks in order $00,01,10,11$ are swap $P$, rotation $R$, add $U$, break $D$. Write $x_i,y_i$ for rows with first bit 0, 1 and $L_j,R_j$ for columns with second bit 0, 1. For example $x_0$ and $y_1$ both have support $\{L_1,R_1\}$. Merge them, retaining one state per distinct row. That gives $2h-1$ rectangles.

For the reverse bound, list columns in this order

$$
R_1,\ L_1,\ L_0,\ (R_i,L_i)_{i=2}^{h-1},\ R_0.
$$

Each successive pair forms one row's entire support. The rows in order are $x_0,y_0,x_1$, then $y_i,x_i$ for $2\le i<h$. At $h=2$ the indexed lists are empty. Select the first endpoint of every pair. No all-one rectangle covers two selected entries because the later row misses the earlier endpoint. Hence $2h-1$ odd states are necessary. Adding the even count proves both minima.

**Impact on the main result.** Replace the witness by this equivalent single-start machine and pad with unreachable states as in [the original argument][main]. With $h=\lfloor n/3\rfloor\ge2$ the deterministic lower bound is unchanged, since the binary language has not changed. The finitely many smaller positive sizes admit a trivial single-start witness for the stated constant $1/8$. At $n=0$ there cannot be a single start. The upstream quantifier there uses arbitrary initial sets. For the four-symbol language itself, the extra state from #80 is still required.

## Could the answer depend on the bit order?

Yes. Complementing either bit position merely permutes rows or columns. Put the rotation at 01 this way. This leaves six layouts, each standing for four bijections between the four named symbols and bit pairs. Even when $P=R$ at $h=2$ we count assignments of names.

Each table entry selects a column in the indicated row. A dash means the row can be omitted. A star means omit that selection only for $h=2$. In the third line use $R_{2\bmod h}$.

| Blocks | $x_0$ | $x_1$ | $y_0$ | $y_1$ |
| --- | --- | --- | --- | --- |
| PRUD | $R_1$ | $L_0$ | $L_1$ | — |
| PRDU | $L_1$ | $L_0$ | $R_1$ | — |
| URPD | — | $R_{2\bmod h}$ | $L_1$ | $L_0$ |
| URDP | $L_0$ | $L_1$ | $R_1$ | $R_0$* |
| DRPU | $R_1$ | $L_1$ | $R_0$* | $L_0$ |
| DRUP | $R_1$ | $L_1$ | $L_0$ | $R_0$* |

For $i\ge2$ the rows are always $x_i=\{L_i,R_{(i+1)\bmod h}\}$ and $y_i=\{L_i,R_i\}$. Select $L_i,R_i$ respectively, except in URPD where we select $R_{(i+1)\bmod h},L_i$ respectively. All selected columns are distinct. Two different tail rows share at most one column, and so do a leading row and a tail row because the leading row has no $L_i$ with $i\ge2$. Neither pair can cover two selected entries in one rectangle. Direct substitution of the four [letter definitions][defs] checks the leading entries against each other.

For the upper bound the omitted row equals a retained row in PRUD and PRDU. In URPD, $x_0=y_0\cup y_1$ as sets of columns. At $h=2$ the final three omissions respectively satisfy $y_1=x_1$, $y_0=x_0\cup x_1$, $y_1=x_1$. Thus the selected rows themselves give matching covers by including an omitted row in each rectangle used in its union.

With arbitrary starts, all 24 assignments need five states at $h=2$. Above two lanes exactly 12 need $3h-1$ states and the other 12 need $3h$. The saving occurs precisely when the swap shares its first bit with the rotation or the break shares its second bit with the rotation. With a single start add one throughout. This concerns fixed two-bit bijections and exact decoding. It gives no minimum over arbitrary binary encodings.

## Reproduction and limits

[Pending.lean](Pending.lean) proves the path pattern, duplicate row and odd-state lower bound for all $h\ge2$ given the stated factorization, reusing the [finite injection lemma](../../model-quantifiers/Selectors.lean). Its [axiom output](pending.log) lists only standard Lean axioms. The automaton reductions and other layouts above are written proofs. [bits.py](bits.py) checks both certificates through 64 lanes and at 127 and 256. It also minimizes the rectangle cover independently for all 168 assignments at widths 2 through 8. See [output](bits.log). The separate attempt to rebuild the upstream import graph was stopped during the first two large imports to limit memory use. It supplies no proof verdict.

Run from this directory with Lean 4.34.1 and Python 3.

```sh
python3 -B bits.py
d=$(mktemp -d)
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -R ../../model-quantifiers -o "$d/Selectors.olean" ../../model-quantifiers/Selectors.lean
LEAN_PATH="$d" lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Pending.lean
```

[old]: ../../model-quantifiers/Starts.md
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L26-L32
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Statements.lean#L31-L45
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Binary.lean#L15-L36
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L80-L108
[layers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L45-L51
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L95-L110
[index]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Logic/Equiv/Fin/Basic.lean#L330-L344
[rotate]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Logic/Equiv/Fin/Rotate.lean#L68-L71
