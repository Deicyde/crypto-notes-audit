# Note 220 · Do the 28 systems suffice for the proof as written?

**Yes. We also found where the number 28 is necessary.** With four fixed labels the paper's [arrangement][layout] gives enough marginals to derive [Theorem 1.1][main]. Lean explicitly retains estimates for only [48 of the 1,655 sets per half](Mirror.md) covered in Section 7.2. The missing estimates follow on the same state. The main proof never assumes them.

Consider any number of calls to the [second-sample result][exists], with any permissible layout and any split of the four labels. Use only the stated [sample inequalities][sample] and [basic entropy inequalities][basic] for the output tables, with a common target table and a separate sample for each call. **Even all such calls using fewer than 28 sites each cannot exclude the paper's separating table.** This counts sites needed by this particular proof. It gives no lower bound on the number of sites for a different entropy inequality.

## The smaller layouts admit the very table the proof must exclude

Let $h$ be the [Vámos table][vamos] on $a,b,c,d$. It assigns 0 to the empty set, 2 to singletons, 3 to pairs other than $ab$, and 4 to everything else. Thus $\mathrm{ZY}(h)=-1$. Giving every spare the same label as its original extends $h$ to a basic table with zero penalty.

For each call let $B$ be the labels held fixed and $A$ their complement. A successful simulation consists of a basic table $S$ on eight systems. For each requested set $W$ we must have

$$
S(W)=S((W\cap A)'\cup(W\cap B))=h(W),\qquad
S(A\mid A' B)\ge h(abcd)-h(B).
$$

Here the prime applies to every element of the indicated subset. The last inequality is required regardless of the list. Such a table passes every positive error tolerance. The simulation treats the unused primed labels in $B$ as trivial. It does not require that $S$ be realizable by a quantum state.

[Twenty exact certificates](slots.py) suffice. Swapping $a,b$ or $c,d$ independently preserves $h$. Up to those swaps there are nine choices of $B$.

* For $B=\emptyset,a,c,ab,abc,acd,abcd$, seven tables match every set.
* For $B=cd$, there is a table matching everything except possibly one selected row, for **each** of $ac,ad,bc,bd,acd,bcd$.
* For $B=ac$, the analogous list is $ab,bc,ad,bd,cd,acd,bcd$.

Each certificate records 16 to 256 numbers, with a common denominator of 1 or 2. A linear program located the tables. The [verifier](slots.py) needs only integer arithmetic. It tests monotonicity and submodularity on all pairs of subsets of the eight systems, then checks the two marginal identities and conditional bound. We also checked both basic inequalities directly on 1,310,720 disjoint triples across the 20 tables. The [log](slots.log) records the subset checks and layout search.

### Why the necessary rows cannot fit

Let $s_v$ be half the size of family $v$. Each [row][rows] has exactly one tested site per listed label. By [laminarity][laminar], two rows must be nested or disjoint. Distinct pair rows are therefore disjoint, as are the two triples $acd,bcd$. Each triple can contain at most one pair. Each pair outside the two triples uses two more sites.

| Fixed labels | Necessary pair rows | Sites occupied at minimum | Other unavailable tested sites | Lower bound on $\sum_v s_v$ |
|---|---|---:|---:|---:|
| $cd$ | $ac,ad,bc,bd$ | $6+2(4-2)=10$ | 4 | 14 |
| $ac$ | $ab,bc,ad,bd,cd$ | $6+2(5-2)=12$ | 2 | 14 |

For both choices the final tested position of each fixed label is forbidden. For $B=cd$, the last tested positions of $a,b$ also occur in the compulsory whole row, with $c,d$ at indices $s_c+2,s_d+2$. Every necessary row contains a tested $c$ or $d$. It cannot be inside the whole row, and it is too small to contain it. Hence it misses both remaining reserved positions.

Thus every layout with fewer than $2\cdot14$ sites omits some required row. One of the tables above supplies its sample, even if the layout adds every other possible request. The [actual twelve rows][twelve] work at 28. The lower bound still holds if several different layouts are used, with a fresh $S$ for each and no further consistency requirement between samples. Extra facts about those samples, a different target witness or a different construction are outside this argument.

## The formal comparison

* **Marginals.** The [record][shows] and [proof][transfer] test the original positions and certain first spares. [Coverage.lean](Coverage.lean) asks instead that each participating family retain at least two tested sites outside the requested set. One must differ from the reserved position. This gives the [swap condition][swap] and recovers both marginal bounds on the same normalized state as all the original properties. It covers the larger list by the count in [Mirror.md](Mirror.md). The extra theorem verifies the error bounds. For exact equality of mirror entropies, the written argument uses conjugate density matrices. The [Lean mirror lemma][mirror] itself equates two Schmidt norms.
* **Final comparison.** [Swap.lean](Swap.lean) places both primed labels into the five-system inequality and uses strong subadditivity once more. The exact cost in the [formal helper][cost] is [84 units of error](Bound.md), against the original upper bound of 92. The formal construction spends $4(16\cdot4+33)=388$ per unit of the largest directed penalty term. This gives $84\cdot388=32592$, which yields the [quantitative separation](Cone.md). The [written calculation][paper] uses 708 in place of 388. Both suffice.
* **Directed terms.** The [original proof][penalty] bounds each by the total penalty $\Delta$. [Rows.lean](Rows.lean) shows that $\Delta/5$ suffices here, even though individual terms can be negative. This factor is exact. Give one site in a six-site family a private fair bit and make every other site constant. Its five outgoing terms are one bit each, and all others vanish.

To see the last estimate, write $H_{ij}=S(i\mid j)$ in one family and let $R_k$ sum row $k$ over all other sites. Weak monotonicity makes any two distinct entries in that row sum to a nonnegative number. Hence every sum over at least two entries is nonnegative. For distinct $i,j,k,l$, strong subadditivity and weak monotonicity give

$$
H_{ij}\le H_{ik}+H_{kj}-S(k\mid ij)\le H_{ik}+H_{kj}+H_{kl}\le H_{ik}+R_k.
$$

There are at least two other entries in row $k$. For $k=j$ the last comparison follows from $R_j\ge0$. Sum over all $k\ne i$. The right side is the entire family contribution, at most $\Delta$. For $H_{ij}>0$ the left side is at least $5H_{ij}$. Nonpositive terms already satisfy the bound.

[Finish.lean](Finish.lean) therefore proves the inequality with coefficient $32592/5$ and recovers the stated $100000$. The [earlier written estimate](../../note-220/Losses.md) gives a smaller coefficient using more of the construction. Sharpness of the two separate steps does not imply sharpness of their product for states.

## Reproduction

With Lean 4.34.1, Python 3.10 or newer and an absolute `LEAN_PATH` for the matching Mathlib build, run `sh replay.sh /path/to/crypto-notes`. The [generator](collect.py) reads the pinned Git objects for the 71 modules leading to the cone separation, 22 from the note and 49 shared. The [script](replay.sh) groups them for checking and compares the Lean and Python logs. The revised proof changes only the last penalty and comparison arguments. The original, revised and wider marginal checks respectively inspect 46, 47 and 2 declarations for axiom dependencies. The statements and the downstream cone proof stay unchanged.

[The traversal](Trace.lean) follows proof values inside the QuantumEntropy namespace and checks selected declarations. It can miss paths through other namespaces. The [original](Original.log), [revised](Revised.log) and [additional marginal](Wide.log) checks report only standard axioms. The numeric tables and distance calculations are separate exact tests and written arguments. This replay does not build the full upstream repository.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L28-L44
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L84-L98
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L96-L106
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L29-L39
[exists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L196-L214
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L19-L25
[basic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L37-L46
[vamos]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L49-L77
[laminar]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Typical.lean#L60-L65
[twelve]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L14-L28
[shows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L47-L61
[transfer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L190-L206
[swap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/EqualityTest.lean#L22-L26
[mirror]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Gluing.lean#L42-L46
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L30-L68
[penalty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L28-L45
