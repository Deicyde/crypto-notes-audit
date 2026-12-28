# Note 162 · The two witnesses to Theorem 1.2 behave differently on random inputs

**The lower bound survives.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/intro.tex#L21-L27) and the [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Statements.lean#L52-L56) both say that *some* linear-space language has no fast word RAM deciding it on every input. They choose different languages to prove this. The difference is large enough to change whether a fast machine can answer correctly on almost all inputs.

Use the uniform distribution on $n$-bit strings, separately at each length. A **timely success** means that the first halt by the deadline gives the right bit. A timeout counts as a failure. Fix any one [RAM](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Definitions.lean#L99-L113) of width $n^{o(1)}$ and any deadline $t(n)=O(n^{3/2-\epsilon})$ for fixed $\epsilon>0$.

| Witness | What happens as $n$ grows? |
|---|---|
| [Paper, Section 7.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/languages.tex#L18-L25) | A one-step machine always answering no is correct on a fraction tending to one. |
| [Lean, `RamSpace.diagonal`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LowerBound.lean#L25-L42) | Every such RAM has a positive fraction of failures at every sufficiently large length. One fixed prefix works for all of them. Among strings starting with that prefix, timely success is at most $1/2+o(1)$. |

The prefix can be extremely long. Its length is independent of the RAM, the deadline and $\epsilon$. The threshold for “sufficiently large” can depend on all three. The one-step comparison uses a deadline of one. This is a mathematical comparison of witnesses. The original theorems make no average-case claim. The stronger result below has a written proof with Lean checks of its finite steps.

## A direct way to tell the languages apart

The paper accepts only inputs of the form $\langle\Pi\rangle 1^w0^r$ for a prefix-free machine code, $w\ge2$, $r\ge1$. Write $p_n$ for its acceptance fraction. The sum of $2^{-|c|}$ over machine codes $c$ is at most one, since code prefixes describe disjoint sets of infinite binary sequences. Consequently

$$
\sum_{n\ge0}p_n
\le \left(\sum_c 2^{-|c|}\right)
   \left(\sum_{w\ge2}2^{-w}\right)
   \left(\sum_{r\ge1}2^{-r}\right)
\le 1/2.
$$

In particular $p_n\to0$. This argument works for every prefix-free encoding and uses only the necessary syntax. [Sparse.lean](Sparse.lean) proves the finite sum bound and convergence directly by splitting the prefix tree.

In Lean, let $U(j)=1^j0$. All suffixes $z$ are allowed in $U(d)U(w)U(a)z$. Membership says $w,a>0$, the simulation fits and the described machine first halts with output zero by step $a^3$. The [actual proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LowerBound.lean#L104-L130) takes one all-zero suffix. Its calculation already forces failure on **every** suffix of the same length for the selected header. That header can grow with the competing RAM's width and deadline, so this alone gives no constant fraction.

A simpler fixed header proves that the witnesses differ even after **any** length-preserving permutation. Take a machine that answers every width-two query with the two-bit word 1, using constant work space. It has some fixed description $d_0$ that works on all sufficiently long inputs by the [universal budget bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Background/Universal.lean#L58-L74). Now set $w=2,a=1$. State one has low bit one and next bit zero, so it rejects in one step. The [space charge](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Estimates.lean#L46-L53) is four. Every long enough string beginning with $U(d_0)U(2)U(1)$ therefore belongs to the Lean language. Its density is at least $2^{-(d_0+6)}$. A permutation within a length preserves density, so the fraction of disagreements is at least $2^{-(d_0+6)}-p_n$.

There is an upper bound too. Every Lean member needs a one immediately after the first zero and another immediately after the second zero. Delete those two ones. The original string can be recovered by inserting them after those same zeros. Thus at most a quarter of all strings are members, even if the last unary field runs to the end. An always-no answer succeeds on at least three quarters of the full input space. The near-half bound below applies **inside a fixed prefix**.

## Why a fixed prefix defeats every fast RAM

We first construct a language $A$ with a stronger property on every block of inputs. We then realize $A$ inside the particular Lean witness. Neither step needs a procedure computing the competitor's width or deadline.

### 1. Enumerate bounded simulations

At length $n$ set $b=\lfloor\sqrt n\rfloor$, $D=\lfloor n^{1/8}\rfloor$ and $B=\lfloor n/(1+\operatorname{bitlength}(n))^2\rfloor$. For $D<2$, give $A$ the value zero. Otherwise list every pair $0\le d\le D$, $2\le w\le D$. There are $q=(D+1)(D-1)$ pairs.

For a string $y$ of length $n$, form one prediction per pair.

1. Use the [six operations of `described`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LowerBound.lean#L19-L27), changing the budget of each universal call from $n$ to **$B$**. A missing answer still defaults to the empty string before reading a word. The [bounded iteration](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Background/Universal.lean#L15-L22) is total even on meaningless descriptions.
2. Choose the largest $a\ge1$ with $a^2w\operatorname{bitlength}(aw)\le B$. It suffices to search through $B$. If none exists, predict zero.
3. Predict one exactly when the [first halt](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Definitions.lean#L62-L78) by step $a^3$ has output one. In particular, nonhalting by that cutoff gives zero.

For our fixed RAM, the proof of [`RAM.exists_described`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LowerBound.lean#L85-L100) supplies constants $d,c$. With the smaller budget, its argument works whenever $c w(n)\le B$. Indeed the [description lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Background/Universal.lean#L72-L74) accepts any sufficient budget. The uniform answer machine uses $O(w)$ space, returns $w$ bits, and the query plus input length has $O(w)$ bits because $n\le2^w$. Eventually the list includes this $d$ and the actual $w(n)$ and the budget suffices on every input of that length.

Also let $T=\max(1,t(n))$, $\theta=\max(1,3/2-\epsilon)<3/2$. Then $\lceil T^{1/3}\rceil$ fits the search since its charge is at most [eight times the simulation bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Estimates.lean#L55-L71), which is $n^{2\theta/3+o(1)}$ or smaller by the [exponent estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Estimates.lean#L189-L204). This is $o(B)$. The strict exponent gap is important here. Merely having $o(n)$ would not suffice. The selected cutoff thus dominates $t(n)$. By [first-halt uniqueness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Languages.lean#L16-L28), **each timely correct answer** of the RAM is a correct prediction in this one column. We need no converse for timeouts.

### 2. Balance each block in small space

Fix the first $n-b$ bits and order the $2^b$ possible suffixes lexicographically. Group strings by their entire $q$-bit vector of predictions. In each group assign the successive labels $0,1,0,1,\ldots$. Equivalently $A(x)$ is the parity of the number of earlier strings in its group.

Any predictor that depends only on the vector is constant within a group. In a group of size $s$ it agrees with $A$ between $(s-1)/2$ and $(s+1)/2$ times. There are at most $2^q$ groups. On **each** block, the fraction correct for every column therefore lies in

$$
\left[\frac12-2^{q-b-1},\ \frac12+2^{q-b-1}\right].
$$

The error term tends to zero since $q=O(n^{1/4})$. The upper endpoint also bounds timely success. If the RAM always halts by its deadline, both endpoints apply. This construction works simultaneously for all listed pairs.

The labeling algorithm never stores the partition. It enumerates earlier suffixes, compares columns one at a time and toggles one bit on a complete match. Keep the input on a two-way read-only tape. A simulated query sees a short query prefix, the unchanged part of the input and the current suffix. A position and a rescan suffice to read a requested input bit, as in [`Reads`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Background/Strings.lean#L89-L110). Store the suffix in $b$ bits. All search counters other than the suffix and the simulation counters use $O(\log n)$ bits.

The [universal routine](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Background/Universal.lean#L80-L93) uses the supplied budget with uniform overhead. The [operation interface](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Oracle.lean#L12-L20) and [state simulation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Space.lean#L191-L219) need a way to answer individual queries and room for the cube charge. Run them with the smaller budget and test the first halt as in [the rejection procedure](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LowerBound.lean#L50-L71). In particular we do not assume that the original helper's full-length budget fits. The input is read virtually and the universal call itself is changed. Space is reused between queries, states, columns and suffixes. The total is $O(B+b+\log n)=o(n)$, with no fast running-time claim. The bounded universal interpreter runs for a finite prescribed number of iterations even if a description encodes the algorithm doing the enumeration.

### 3. Transfer to the original language

Make one fixed Turing machine for the [query format](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Definitions.lean#L89-L109). For width two, strip the two unary fields and the four argument bits, leaving $x$. Compute $A(x)$, then return the bits of word **1 if the label is one, 3 otherwise**, for all six operations. The query prefix has length $8+k$ for operation $k\in\{0,\ldots,5\}$. The transducer uses $o(n)$ space and emits two bits. The original universal budget **$n$** consequently suffices for some fixed description $d_*$ on every sufficiently long input and every such query. The [word decoder](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/Background/Strings.lean#L41-L46) recovers the chosen word.

Take $H=U(d_*)U(2)U(1)$ of length $h=d_*+6$. The described object is a single width-two machine for this input. The separate requirement $n\le2^w$ on competing RAMs does not apply to fields parsed by `diagonal`. The first state after a step is the chosen word. Both words halt, and precisely word 1 rejects. On all long enough inputs starting with $H$, membership in `diagonal` is exactly $A(x)$.

Eventually $n-b\ge h$. Every block extending $H$ therefore has the bound just proved. Over **all** strings at each sufficiently large length, the fraction of failures is at least

$$
2^{-h}\left(\frac12-2^{q-b-1}\right).
$$

This excludes the explanation that the lower bound comes from a few strings at widths where the [textbook representation loses data](../access162/README.md). The proof above addresses the more general RAM in Theorem 1.2 directly. It uses neither the textbook compiler nor any width-one ambiguity.

## Reproduction and limits

Run `sh replay.sh` here with Elan, Lean 4.34.1 and Python 3. The [runner](replay.sh) checks [29 axiom reports](expected.log) and the [finite checks](check.log). Run `python3 -I -B verify_source.py /path/to/crypto-notes` with a checkout containing the pinned Git objects to repeat the [source comparison](source.log).

* [Sparse.lean](Sparse.lean) proves the density statements for any Boolean language satisfying the paper's syntax. Its integer `mass` at cutoff $m$ is $2^m\sum_{n\le m}p_n$ by its recurrence. The convergence theorem gives the bound for every reciprocal integer.
* [Header.lean](Header.lean) checks first-halt stability, failure for an arbitrary suffix, the one-step embedding given the answer bits, and the two-bit shortening argument. The [source comparison](verify_source.py) matches seven fragments. Universal execution, word reading and the space formula are parameters. The predicate passes them explicitly, and the file supplies the point update on memory.
* [Alternate.lean](Alternate.lean) proves the bound for arbitrary lists of prediction vectors, including the count of possible vectors and recomputation from earlier occurrences. [The finite test](check.py) also explores timeouts, malformed final fields and examples attaining the combinatorial bound.

These Std files do not rebuild the upstream project. The construction of the uniform transducer, its resource estimates, the application of upstream simulation results and the asymptotic transfer to the original `diagonal` are written arguments. The full strengthened lower bound has not been formalized in Lean.
