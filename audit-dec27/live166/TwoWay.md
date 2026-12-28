# Does the direction of acceptance matter for Theorem 1.1?

**The same two state bounds hold for deterministic machines recognizing the complement.** This extends the theorem to the other choice of answer with exactly the same state count in the bound. There is no need to complement a looping machine. There is also a restricted two-way nondeterministic extension when all configurations halt and accepting path counts are bounded.

## What the source guarantees

The [theorem and model][intro] allow rejection by divergence. The [paper's transitions][paper] and [formal definitions][machine] allow a stationary head, moves in either direction within the markers, immediate acceptance or immediate rejection. The start is at the left marker. Only finite acceptance counts. Although `tape` is a function on all natural numbers, the initial cell and marker restrictions keep all reachable cells in $0,\ldots,n+1$ by induction. A state set of size zero cannot supply the required start. The paper's exponent $\lfloor(h-2)/7\rfloor-1$ is recorded [in Lean][statements] by multiplying the state count by two. This is equivalent even for $2\le h<9$, when the paper's lower bound is $1/2$.

The [labeling proof][labels] assigns zero to configurations leading to finite acceptance and one everywhere else. Rejecting configurations have no extra constraint. The label is unchanged by a deterministic step, and any consistent labeling must carry zero back along a finite accepting run. Thus a start label of one is possible exactly on nonaccepted words, including loops. Two adjacent columns of labels form the [cut of dimension $2s$][cuts]. The [main proof][main] applies both [dimension bounds][bounds] to a system solvable exactly when the lane product is zero, giving

$$
2^{\lfloor(h-2)/7\rfloor}\le 2s,\qquad
2^{2(h-10)/7}\le 2s.
$$

A machine that accepts nonlive inputs would instead yield equations solvable on live inputs. Swapping the two halting transitions on a stationary loop changes nothing. So an extra argument is needed for the other polarity.

## Dualizing the equations

Use the precise [scalar-left interface][system]. Regard the ends as linear relations $F\to V$ and $V\to0$ and each letter as a relation $V\to V$. The full composition is a subspace of $F\times0$. Solvability is membership of $(1,0)$, which distinguishes the full scalar line from the zero subspace.

For a relation $A\subseteq U\times V$ define $A^\dagger\subseteq U^*\times V^*$ by requiring $\phi(x)=\psi(y)$ for every $(x,y)\in A$. This construction respects composition **in reading order**. Indeed if $B\subseteq V\times W$, matching middle functionals give the outer equality immediately. Conversely, suppose $\phi(x)=\chi(t)$ for every $(x,t)$ in the composite. Define a functional on the sum of the middle projections by

$$
\psi(y+z)=\phi(x)+\chi(t),\qquad (x,y)\in A,\quad (z,t)\in B.
$$

The value vanishes on every representation of zero, since $z=-y$ makes $(x,-t)$ a pair in the composite. Subtracting two representations shows well-definedness, and addition and scalar multiplication give linearity. Extend to all of $V$ by completing a basis. Setting either summand to zero gives both required local equalities.

Now dualize every letter and both ends, identifying $F^*$ with $F$ by evaluation at 1. The composite switches the two possible scalar subspaces. The dimension at every cut is unchanged. This works also for the empty word, where the two ends compose directly. Hence either polarity of the original system yields the dimension bounds above. Taking the system from a deterministic machine accepting nonlive inputs proves the claimed extension. This does not construct a same-size complementary automaton.

## A restricted two-way nondeterministic extension

Let $N$ have $s$ states and the [source transition-set semantics][machine]. Assume on **every input** that

* the graph of moves on all legal configurations is acyclic, including configurations unreachable from the start, and
* at most $K$ accepting computations start in the initial configuration, for a fixed finite $K$.

Choose a prime $p>K$. Use a scalar $t$ propagated unchanged across the tape and impose the following homogeneous equations over $\mathbb F_p$ at each cell $i$ with symbol $\sigma_i$, including markers.

$$
x_i(q)=t\,1[\mathrm{accept}\in\delta(q,\sigma_i)]
+\sum_{\mathrm{go}(r,d)\in\delta(q,\sigma_i)} x_{i+d}(r).
$$

An immediate reject contributes zero. The left end takes its scalar input as $t$ and requires $x_0(q_{\rm start})=0$. The cut after cell $i$ is $(t,x_i,x_{i+1})$. A letter checks equality of shared coordinates and imposes its equations using the two adjacent cuts. The left marker uses just $x_0,x_1$, and the right marker just $x_n,x_{n+1}$. The forbidden outward moves make this sufficient even at $n=0$. These conditions are linear subspaces of the required types.

With $t=1$ every configuration count is uniquely determined by reverse topological order. It equals the number of accepting runs modulo $p$ by partitioning on the first transition. The start count vanishes exactly for nonacceptance since its true value lies in $[0,K]$. Only the start count needs this bound. Applying the source's finite-field dimension bounds, using duality if needed, gives the two displayed inequalities with **$2s+1$** in place of $2s$ for machines recognizing either polarity. The extra scalar is included. The same proof works if some fixed prime never divides a positive start count. This is a restricted extension of the proof method. The [discussion of general two-way nondeterminism][companion] makes no such assumptions.

## Why the halting hypothesis is doing work

Two two-state examples show exactly how the count equations can fail. Neither contradicts the source's deterministic labeling proof.

* **One accepting run, spurious zero.** From the start either accept immediately or stay and enter a state that loops forever. There is exactly one accepting run. At the left marker the equations read $s=1+q$ and $q=q$. Taking $q=-1$ gives $s=0$ incorrectly. Other cells can be assigned the same values.
* **Halting from the start, spurious inconsistency.** The initial state moves right from the left marker, rejects on 0 or the right marker and switches in place to a second state on 1. The second state accepts immediately, but on 0 it can also loop in place. Every start computation halts and both states occur on an accepting input. On input 0 the second state at the letter is unreachable, yet imposes $q=1+q$. No field has such a solution, even though the word is rejected.

[Machines.lean](Machines.lean) uses verbatim [lines 19–58][machine1] and [63–73][machine2] of the source under its [CC0 option][license], with a local natural-number notation and sets implemented as predicates for Std. The hashes in [check.py](check.py) compare the excerpt bytes to the pinned slices. Lean checks a deterministic loop, finite acceptance in the two examples, the hidden transitions and the two local characteristic-two equation tests. The global path counts and the two extension proofs here are written arguments. As a separate finite check, Python exhausts composable pairs of subspaces over $\mathbb F_2$ and $\mathbb F_3$ at middle dimension 2, left dimension 1 or 2 and right dimension 0 or 2. It verifies the dual identity, including the switch for scalar-to-zero composites. See the [replay and limits](README.md#reproduction-and-limits).

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L26-L30
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/relations.tex#L3-L24
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L19-L76
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Statements.lean#L15-L25
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Labeling.lean#L14-L48
[cuts]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Labeling.lean#L45-L85
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Main.lean#L25-L43
[bounds]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Equations.lean#L69-L82
[system]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L123-L137
[companion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/tex/intro.tex#L34
[machine1]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L19-L58
[machine2]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000166-sakoda-sipser-one-way-liveness/lean/TwoWayAutomata/Definitions.lean#L63-L73
[license]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/README.md#L5
