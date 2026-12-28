# Note 213 · What happens when neither product is long enough?

**The main result survives.** We [proved in Lean](Short.lean) that the [subgroup test in Theorem 5.2][test] still works with two fewer entries outside each subgroup, down to a minimum of one in characteristic two and two in odd characteristic. The change matters because the [original last step][finish] needs one of two products to reach a particular length. At the reduced count both can be too short. A second use of the paper's translation argument resolves this case.

For example, in $C_4\times C_2$ the paper asks for seven nonzero entries. Five suffice under the revised subgroup tests. Four can pass every smaller quotient test and still miss exactly one point. [The same obstruction occurs in arbitrarily high rank](Period.md).

## Precise statement and scope

Let $G$ be a finite abelian $p$-group. For each proper subgroup $H$, set $K=G/H$ and $d=d(K)=\sum_i(q_i-1)$ for the orders of the cyclic summands of $K$. In a multiset of elements of $G$, suppose the number of occurrences outside $H$ is at least

$$
\max\{c_p,2d-3\},\qquad c_2=1,\qquad c_p=2\text{ for odd }p.
$$

Then every element of $G$ is a subset sum. This is `audit_subgroups`. The original $2d-1$ implies this condition, including on the smallest quotients. In `audit_floor_le` we use that $X^v-1$ is nonzero for $v\ne0$, and in odd characteristic its square has coefficient $-2$ at $v$. [Olson's lemma][olson] gives $d\ge c_p$. One occurrence in $C_3$ explains the need for the odd floor.

We used the strengthened criterion to rederive the exact Lean statements of [Theorem 5.1][claims] and [Theorem 1.1][basis]. For a prime power $q$, in a group of exponent dividing $q$, the union of $2(q-1)$ generating multisets still covers after **any list of at most $\min(3,q-1)$ erasures**. For $q=2,3,4$ this budget is best possible, as identical copies of $1$ in $C_q$ show. For larger $q$ the [earlier written deletion result](../../note-213/Mixed.md) gives a larger budget. Here we check a different argument formally.

Indeed, [the argument for generating sets][sets] provides at least $2d$ outsiders before erasure. Each generating multiset also has at least one outsider, so the count starts at no less than $2(q-1)$. Subtracting the budget preserves both $2d-3$ and the floor. Repeated values are removed one occurrence at a time. The proofs `audit_sets` and `audit_bases` specialize this to the [original erasure theorem][groups] and the [basis theorem][main]. See [the separate count of how many index subsets realize each target](Fibers.md).

## Proof of the shorter bound

Use [Proposition 5.5][split]. The subset sums of one part fill the subgroup $H$ it generates. If $H=G$, stop. In $K=G/H$ the remaining positions form two disjoint lists $R,T$ with nonzero products $f,g$ of factors $D(v)=X^v-1$ in $\mathbb F_p[K]$. We identify products with their coefficient functions. A [nonzero coefficient][coeff] certifies a subset sum. The omitted positions project to zero. Every proper subgroup of $K$ therefore misses at least $c_p$ entries of the two lists together, by taking its preimage in $G$.

Suppose a target in $K$ is missing. No selection of $d$ or more positions can have a nonzero product since [that would cover every target][olson]. With $|R|\ge |T|$ and $|R|+|T|\ge 2d-3$, we have $|R|=d-1$ and $|T|\ge d-2$. This count also works at $d=1$, where the floor rules out two empty lists.

1. Let $L$ be the [period subgroup][periods] of $f$. It is proper since $f$ is nonzero and misses a point. Every member of $T$ is in $L$, since adding it to $R$ makes a product of length $d$. Moreover $L\le\langle R\rangle$. Any period is the difference of two support points, both subset sums of $R$. Consequently $R$ generates $K$.
2. Choose an occurrence $b$ in $R$ outside $L$. Set $h=D(b)g$. It is nonzero since the support of $g$ is nonempty and contained in $L$. The product $h$ has at least $d-1$ factors, so every other occurrence of $R$ is a period of $h$. Also $h(z+b)-h(z)$ is constant in $z$. Indeed every second difference of $h$ vanishes by Olson's lemma and the [coefficient identity][difference].
3. Choose $y$ with $g(y)=a\ne0$. Since $g$ is supported inside $L$, we have $h(y)=-a$ and $h(y+b)=a$. In characteristic two these values coincide. Otherwise choose another occurrence $w$ outside $L$, possible by the floor. It belongs to $R$ and is a period of $h$. Thus $h(y+w)=-a$. As $g(y+w)=0$, this forces $g(y+w-b)=-a\ne0$. In particular $y+w-b\in L$, so $h(y+w-b)=a$. The constant difference along $b$ is now both $2a$ and $-2a$. This is impossible in odd characteristic.
4. In the remaining case $b$ is a period too, by constancy of its difference. All of $R$ consists of periods, so $h$ is constant and nonzero. Its support covers the missing target, a contradiction. Lifting back to $G$, the first part corrects the error in $H$ without reusing any positions.

The check of step 3 in Lean is `audit_reflect`. The second outsider is a different **position**. Its value may also be $b$.

## Testing the edge of the argument

The four vectors $(0,1),(1,0),(1,1),(1,2)$ in $C_3^2$ have three entries outside each line. They miss exactly $(0,2)$. Here $d=4$ and the revised requirement at zero is five. This also rules out a uniform decrease to $2d-4$ for odd primes. For qualifying lists of lengths three and two in this plane, our [enumeration](odd.py) found 144 pairs where one transfer to the longer side works and four where two transfers in the reverse direction are needed for a nonzero product of length four. Lists are unordered internally and signs are normalized. Negation only translates subset sums and multiplies a product by a unit.

In $C_9\times C_3$ take those same four coordinate pairs, twelve copies of $(3,0)$ and $j$ extra copies of $(1,0)$. We [tested all nine proper subgroups](odd.log).

| $j$ | Positions | Subgroup test | Missing points |
|---:|---:|---|---|
| 0 | 16 | One short at zero and modulo $\langle(3,0)\rangle$ | $(0,2),(3,2),(6,2)$ |
| 1 | 17 | Meets the revised count exactly at both | None |
| 3 | 19 | Meets the original count at both and passes every other test | None |

Here $d(G)=10$. Even on the last input every ten-position product in the original group vanishes. It must include at least three copies of $D(3,0)$, whose cube is zero. This is why the quotient matters. The [classification for products one short](Exchange.md) gives a second family at the original threshold, with all admissible decompositions identified.

## Verification limits

[The Lean log](Short.log) checks 36 selected declarations from each of four roots, counting the root itself if listed. The two original proofs reach 17 and 23, the two alternate proofs 25 and 33. All four share 15, including the [level selection][levels], the split and Olson's bound. The alternate proofs avoid `exists_large_half` and the published `criterion_by_subgroups`. This independently checks the last argument and still relies on the common earlier lemmas. All 24 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

Run `sh replay.sh /path/to/crypto-notes` with an absolute `LEAN_PATH` for the pinned Mathlib dependencies. The [script](replay.sh) uses Lean 4.34.1. The [assembler](bases.py) bundles eight pinned module bodies into one module with scoped sections. We checked the bodies against Git, repeated compilation with fresh imports and matched the proof transcript and four Python logs. We did not rebuild the original module boundaries. The extremal examples, exchange classification and multiplicity arguments in the companion files are written proofs with finite checks. The audit makes no priority claim for any strengthening.

[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L9-L18
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L95-L112
[olson]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/Olson.lean#L145-L161
[claims]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Statements.lean#L65-L84
[sets]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L113-L148
[groups]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L3-L7
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/intro.tex#L9-L19
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture.lean#L78-L89
[coeff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L49-L62
[periods]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L74-L87
[difference]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Conjecture/GroupRing.lean#L28-L30
[levels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Levels.lean#L59-L115
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/lean/AdditiveBases/Statements.lean#L13-L21
