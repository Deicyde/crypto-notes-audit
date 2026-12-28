# Note 155 — How much stronger could the one-word bound be?

**Theorem 1.1 survives.** The [paper] and [Lean conclusion] count *all* labelled edges. The [paper argument] and [Lean lemma] first charge each word separately. We checked whether requiring a single program for the full function, on all outside assignments, forces an asymptotically larger charge for an arbitrarily chosen word.

**Matching construction for the local bound.** Let $m=2^b$, $D=2b$, $b\ge1$. Designate any $q\le\lfloor\sqrt m\rfloor$ words in advance. There is one acyclic program computing the [actual duplicate predicate] with exactly one accepting path on yes inputs, none otherwise, and $O(b\sqrt m)$ labelled edges **per designated word simultaneously**. It works for parity and nondeterminism, and with unit weights over any field. This matches the order of the lower bound $0.27 b\sqrt{m-1}-1$ on [reads]. It says nothing comparable about total size. The other words can cost exponentially many edges. The [sum over disjoint blocks] remains valid.

## One fixed graph

Write $\rho$ for the entire input outside the designated words. A wire conditioned on any subset of outside assignments abbreviates parallel private paths, one per allowed assignment, testing its full list of literals. For fixed $\rho$ exactly one such path works if enabled. These edges count towards [size], but read no designated word. This compiles all row-dependent choices below into a single graph.

Accept immediately on an outside duplicate. Otherwise let $S$ be the set of outside words. Test all pairs of designated words in order, stopping at the first equality. Each comparison reads successive bit pairs until the first difference or the end, costing $O(D)$ labelled edges. This charges each designated word $O(Dq)$. Finally test each designated word $Y$ for membership in $S$, stopping at the first match. These tests have two exits and exactly one consistent complete path to one of them. Hence even multiple duplicates cause no ambiguity.

## A dictionary whose addresses are cheap to read

Use stages of capacity $r=2^j$ for $j=b,b-1,\ldots,0$. At a stage, at most $r$ words remain. Address a table by two binary trees of depth $\ell=\lceil(j+6)/2\rceil$ evaluated on the **same** query $Y$. In each cell store its unique remaining word if there is exactly one. Leave other cells empty and pass all colliding words to the next stage. We show choices exist leaving at most $r/2$ words. Thus the last stage leaves none.

For $r<\sqrt m$ all levels are dense. Otherwise the first $k=\lceil\ell/2\rceil$ levels are dense. At a dense level branch on parity with a fresh uniform binary mask on all $D$ bits. At a sparse level $t$ (numbered from zero), use $128(\ell-t)$ slots. Each slot independently draws a uniform cyclic shift $c$ modulo $D$ and a fair bit $a$. Node $i$ contributes $aY_{(i+c)\bmod D}$ to its parity in that slot. Share these two random choices across all nodes of the slot. Choices across levels and trees are independent.

Fix two distinct words at distance $d$. Conditional on reaching the same node, dense survival is $1/2$. At a sparse level with $w$ slots it is
$$
\frac{1+(1-d/D)^w}{2},
$$
since any sampled difference leaves at least one fresh fair coefficient. The common node depends only on earlier choices. For $d\ge D/64$ this is at most $(1+4^{-(\ell-t)})/2$, since $(63/64)^{128}<1/4$. The product of corrections $\prod_{h=1}^L(1+4^{-h})\le 2-4^{-L}$ by induction. Both trees together therefore give collision probability at most $4/4^\ell\le 1/(16r)$. This bound also holds for all distinct pairs in an all-dense stage.

Union over at most $r$ such partners costs at most $1/16$ per word. For a large stage, the remaining close partners number at most
$$
\sum_{d\le D/64}\binom Dd\le 64^{D/64}(1+1/64)^D\le 2^{D/8}=m^{1/4},
$$
by weighting the binomial sum and using $(65/64)^{64}<4$. Their two dense prefixes give probability at most $2^{-2k}\le 2^{-\ell}\le 1/(8\sqrt r)$ each, costing at most $1/8$ in total. In expectation at most $3r/16$ words remain. Fix a successful choice separately for every outside row and stage, then compile the choices as above.

## Counting fixed literal edges, including unused ones

A dense parity node uses at most four literal edges per bit for two accumulator states and two outcomes. A zero coefficient can bypass the test by an outside guard. For each sparse slot with $n=2^t$ nodes reserve $\lfloor n/D\rfloor+1$ banks of $D$ coordinates, each with the same four literal edges per coordinate. Route node $i$ through bank $\lfloor i/D\rfloor$, coordinate $(i+c)\bmod D$, and back to its own next state using outside guards at both ends. For fixed $\rho$ no two nodes share a bank-coordinate pair, so no path can switch nodes. Separate slots and levels in topological order. Even the union of all choices is acyclic.

For a large stage the tree costs in reads of $Y$
$$
O\left(D2^k+\sum_{t=k}^{\ell-1}128(\ell-t)(D+2^t)\right)
=O(Dr^{1/4}+D\ell^2+\sqrt r),
$$
using $\sum_{t<\ell}2^t(\ell-t)=2^{\ell+1}-\ell-2$. Small stages use $O(D\sqrt r)$ each. Summing the geometric terms and the polynomial overhead across stages gives $O(\sqrt m+D m^{1/4}+Db^3)=O(\sqrt m)$ since $m=2^b$.

To check stored bit $h$, first read $Y_h=\sigma$. For each proposed outcome use a fresh forward left tree and a reversed right tree, adapting the [two-tree lookup]. Connect each leaf pair by a wire enabled exactly when “cell occupied and stored bit equals $\sigma$” has that outcome. The forward path determines one left leaf. Tracing backwards from the exit determines one right leaf. Only their connecting wire can give a complete path, for exactly one outcome. There is no query literal per cell. Use identical choices of addresses and contents across all $D$ checks. On the first failure proceed to the next stage, otherwise accept. Empty cells fail. This multiplies the tree cost by $O(D)$ plus $O(Db)$ selector reads, giving the claimed bound.

## Verification and limits

[Routing.lean](Routing.lean) proves the bank injection and capacity, first failure and cell equivalence, slot identity, correction product, budget addition and finite averaging. [Axiom output](Routing.log) uses only standard Lean axioms. The probabilistic argument, graph compilation and asymptotic accounting above are hand proofs.

[banks.py](banks.py) checks a shortened two-stage graph with one-bit addresses in each tree for $m=4$, two designated words. It checks acyclicity and counts paths up to multiplicity two on all 65,536 inputs with outside guards represented by masks. All 21,856 yes inputs have exactly one accepting path and all others have one rejection path. It also tests slot allocations and numerical bounds separately. This small example does not instantiate the general random construction. See [output](banks.log).

Replay with Python 3.10+ and the pinned project's compiled Lean dependencies on LEAN_PATH.

```sh
python3 -I -B banks.py
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Routing.lean
```

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/intro.tex#L7-L12
[Lean conclusion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/TwoEqualWords.lean#L87-L94
[paper argument]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/rank.tex#L74-L89
[Lean lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/TwoEqualWords.lean#L47-L60
[actual duplicate predicate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Functions.lean#L17-L21
[reads]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Method.lean#L24-L25
[sum over disjoint blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/rank.tex#L66-L68
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk/Definitions/Programs.lean#L54-L85
[two-tree lookup]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000155-nondeterministic-bp-beyond-nechiporuk/tex/storage.tex#L46-L49
