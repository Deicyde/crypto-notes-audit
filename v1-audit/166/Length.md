# Note 166 · Can a different machine at each length avoid the lower bound?

**No, once the length is sufficiently large.** [Theorem 1.1][paper] and [the formal statement][formal] require one machine to work at every length. The [replacement step][replace] can compare words of different lengths. On short inputs the same numerical bound can be false. But the **original state bound** holds separately at every sufficiently large exact length, even if the entire transition table can depend on that length.

Here is a transfer using the actual four letters. Any larger allowed alphabet can be restricted to them. Fix $h\ge16$ and any positive state budget $s$. Set

$$
A=(s+2)^{s+1},\quad B=2^{h-1}A,\quad L=2h^3(2h+1)+2A.
$$

If a deterministic two-way machine with at most $s$ states gets liveness right on **all words of one length** $N\ge A+LB$, then

$$
2s\ \ge\ 2^{2(h-11)/7}.
$$

For $h\ge20$ the exponent is at least $\lfloor(h-2)/7\rfloor$. For $16\le h\le19$ this forces at least two states, exactly the lower bound needed. For $2\le h\le15$ the initial state already suffices for the inequality. Thus a threshold depending only on $h$ is obtained by substituting the largest integer budget violating Theorem 1.1 when such a positive budget exists.

## Padding has to respect the machine

Use [the paper’s transitions][model], including stays and infinite runs. Write $P,R,U,D$ for [swap, rotation, edge addition and lane deletion][letters]. Appending $k$ copies of $U$ before the right marker preserves liveness because every lane has a straight edge. But a two-way machine can notice how many copies we used.

Summarize such a suffix by starting at its leftmost cell in each state. Record the first exit to the left with its state, acceptance, or failure. Failure includes looping forever without exiting. For $k=0$ start at the right marker. There are at most $(s+2)^s$ summaries. Prepending one cell determines a new summary from the old one. Run inside that cell and use the old summary for each excursion to the right. An infinite sequence of returning excursions also means failure. Hence there is a period $1\le p\le A$ from index $A$ onward. This period can be even.

We need encodings whose lengths are multiples of $p$. Simply padding the original four letters with identities can fail. For even $h$ both permutation letters are odd. Neither of the other letters can occur in a word spelling a permutation, since a product in a finite monoid can be invertible only if every factor is invertible, and both are nonidentity idempotents. Thus **no even-length word spells the swap** at even width.

## Reserve one lane

Use $h-1$ active lanes and one spare $b$. Each of the four letters on the active lanes has a word on $h$ lanes with exactly its edges and none involving $b$ at either boundary.

* First obtain any addition $U_{ij}=I+E_{ij}$ for distinct lanes or any deletion $D_i=I-E_{ii}$. By [permutation generation][perm], a word in $P,R$ can send $(i,j)$ to $(0,1)$. A shortest such path has fewer than $h(h-1)$ steps. Apply the basic operation and undo the path, replacing each inverse rotation by $h-1$ rotations. Repeat the whole word twice. Idempotence preserves the operation, and the new length is even and at most $2h^3$.
* Start every block by deleting $b$. Addition and deletion on the active lanes are now immediate. If lane $y$ is empty, $U_{xy}D_x$ moves the contents of $x$ to $y$ and leaves $x$ empty. To cycle $0,\ldots,r-1$, move $r-1$ to $b$, then $i-1$ to $i$ for $i=r-1,\ldots,1$, then $b$ to zero. This works for the swap and rotation. It takes at most $2h+1$ elementary operations including the initial deletion.
* Append copies of $PP$ to reach a multiple of $2p$. This adds fewer than $2A$ letters. Each block therefore costs at most $L$.

Write $E(w)$ for the concatenated blocks. Then $E(w)U^k$ is live exactly when $w$ is live on $h-1$ lanes. This includes the empty word, where both are live.

## From one exact length to all words

For any $w$ of length less than $B$, both $N$ and $N-|E(w)|$ are at least $A$ and differ by a multiple of $p$. Their suffix summaries are identical. The machine on $E(w)U^N$ therefore gives its answer on $E(w)U^{N-|E(w)|}$, and the latter is correct by the exact-length promise.

Why can the same **fixed** suffix $U^N$ now be used for arbitrary $w$? Summarize the left marker and $E(w)$ from the right, recording an outcome for each possible entering state and one more for the initial configuration. There are at most $A$ summaries. Appending a block updates this summary by the same excursion argument. The two summaries together determine acceptance by alternating excursions, with a nonterminating computation counted as failure. Track also the subset of active lanes reachable after reading $w$ from all initial lanes. This gives at most $B$ combined prefix records. Any shortest disagreement has fewer than $B$ letters, since otherwise a repeated record permits deleting the intervening letters. We just ruled out every such disagreement.

Finally apply [the automaton’s equations][labels] on [the original space of dimension twice the state count][cut]. Keep the left condition, use [the relation of each entire block][rel] as its letter condition, and use as the new right condition the set of vectors that can cross $U^N$ to the old right condition. This is a subspace by linearity. [Concatenation and solvability][rel] give exactly the complement of liveness on $h-1$ lanes, with no extra dimension for the blocks or suffix. The [stronger equation bound][strong] gives the claimed inequality. This avoids assuming that a two-way head entering a block automatically knows at which end it entered.

## Where the objection really applies

For $2\le N\le 2^{(h-17)/(63\log_2 h)}$, the [short-word construction][short] with [constant nine][nine] gives a machine correct through length $N$ with at most

$$
h^{9\lfloor\log_2 N\rfloor}\le 2^{(h-17)/7}<2^{\lfloor(h-2)/7\rfloor-1}
$$

states. Thus the length restriction can make the numerical bound fail even at growing lengths. Our sufficient threshold is very large and leaves the intermediate range open. Neither the paper nor Lean asserts the unrestricted numerical bound for every short length.

## Checks

[Length.lean](Length.lean) verifies eventual periodicity, the short representative and the exact-length transfer **given** the finite summaries and alignment hypotheses. It imports the [earlier injection lemma](../../model-quantifiers/Selectors.lean). [Its log](Length.log) lists the axioms. The machine summaries, spelling, linear-system reduction and comparison of exponents are written arguments. We did not rebuild the upstream theorem.

[The Python check](lengths.py) evaluates every row of the constructed blocks on 18 widths through 37, tests alignment for periods 1 to 128, and compares summarized suffixes with direct runs for all 2,304 two-state choices of the repeated letter and right marker. [Both periods one and two occur.](lengths.log) It also checks all 10,616,832 two-state runs on a tape with two distinct letters between the markers, varying the four transition tables and initial state. Direct simulation and alternating the two summaries agree throughout. To reproduce from this directory with Python 3 and Lean 4.34.1, run

```sh
python3 -B lengths.py | diff -u lengths.log -
d=$(mktemp -d)
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -R ../../model-quantifiers -o "$d/Selectors.olean" ../../model-quantifiers/Selectors.lean
LEAN_PATH="$d" lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Length.lean | diff -u Length.log -
```

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L18-L30
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Statements.lean#L15-L25
[replace]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Equations.lean#L33-L61
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/relations.tex#L3-L9
[letters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L95-L114
[perm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Elementary.lean#L54-L60
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Labeling.lean#L79-L89
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Labeling.lean#L45-L49
[rel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Equations.lean#L16-L31
[strong]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Equations.lean#L77-L82
[short]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Statements.lean#L79-L83
[nine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L155-L163
