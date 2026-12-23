# Note 142 · Four-sphere recognition with identical finite quotients

**Finding.** The dimension-zero issue in audit #6 does not affect the four-dimensional theorem. In fact, the source gives enough to prove a stronger promise result. There is a computable map from programs and inputs to triangulated, closed, connected PL integral homology 4-spheres $M$ with these properties.

* If the program halts, $M$ is PL homeomorphic to the standard $S^4$.
* If it runs forever, $\pi_1(M)$ contains a nonabelian free group of rank two.
* **In both cases every homomorphism from $\pi_1(M)$ to any finite group is trivial.**

Thus even a guarantee of *no nontrivial connected finite covers* leaves recognition undecidable. The negative instances are not even homotopy spheres. This result does not address how to recognize the standard PL sphere among simply connected homology spheres.

The argument below is an additional mathematical deduction from the pinned source. The [standalone Lean check](Diagonal.lean) verifies the abstract diagonal argument and its infinite-sequence variant. The applications to topology and the enumerability of the searches are mathematical arguments here. No priority claim is intended.

## What the formal theorem really takes as input

[The complex and manifold definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L10-L21) use finite, downward-closed sets of faces on natural-number vertices. The empty collection passes the closure condition, but its realization is empty, as is the realization with only the empty face. Both fail [the path-connectedness requirement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L65-L69), which includes nonemptiness. The chart definition in positive dimension is [proved equivalent to the vertex-link condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Combinatorial.lean#L398-L401). The [homology predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L44-L48) documents $n\ge1$ but permits $n=0$ and then asks twice for $H_0=\mathbb Z$. The [actual theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L36-L52) uses $n=4$. Its [integral homology proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homology/Sphere.lean#L159-L172) uses modular coefficients in degree three to address possible torsion in degree two.

The quantifiers give a computable map on words for **each fixed finite presentation**. No uniform choice over all presentations is required below. [Computability on faces or placed-pair data](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Codes.lean#L16-L33) excludes auxiliary proofs or an oracle for the group. The [triangulation step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/Algorithm.lean#L97-L101) returns a computable complex with a PL equivalence. [Recognition algorithms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L18-L25) can behave arbitrarily off their promised domain.

## Why all outputs can meet the extra promise

**1. Fix a universal input set.** Write $U(e,y)$ for “program $e$ halts on input $y$,” with pairs of naturals effectively encoded. This set is computably enumerable. The bare existence of an unsolvable word problem would not by itself give the particular reduction we use. Two stronger intermediate results in the shared library suffice.

* [Minsky.lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/Minsky.lean#L149-L161) maps every enumerable set to reaching zero under iteration of a fixed Collatz-like map $g$ with $g(0)=0$. The starting integer is a computable function of the input.
* [CollatzGroup.lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/CollatzGroup.lean#L133-L138) turns this reachability problem into equality to the identity for test words in one finite presentation. [The final composition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability/NovikovBoone.lean#L8-L13) records computability of the test-word map.

Apply this chain once to $U$ and compose with [the sphere reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L56-L69). Call the resulting total algorithm $F(e,y)$. It already gives the two halting alternatives and the integral homology promise.

**2. Enumerate violations.** Given the face set, compute a presentation of the fundamental group. Collapse a spanning tree of the connected 1-skeleton, take one generator for each remaining unoriented edge with a chosen orientation, and impose the oriented boundary word of every triangle. Tree edges give the identity and reversed edges give inverses. This is the usual cellular presentation by van Kampen, since higher cells do not change the fundamental group.

Enumerate all finite multiplication tables, check the group axioms, and try all assignments of the generators satisfying the relators. Signal $B$ if any assignment has nontrivial image. This search succeeds exactly when some nontrivial finite quotient exists, by taking the image. A standard sphere never triggers $B$.

**3. Force the search to fail.** For any computably enumerable set $A$, take a program with index $i$ whose instructions on input $(e,x)$ are to run two searches in parallel and halt as soon as either succeeds.

1. Wait for $x$ to be enumerated in $A$.
2. Compute $F(e,(e,x))$ and wait for $B$ on this output.

The program uses its input $e$ as ordinary data. After fixing its code $i$, define

$$
R_A(x)=F(i,(i,x)).
$$

If $B$ ever succeeded on $R_A(x)$, program $i$ would halt on $(i,x)$. The defining property of $F$ would make that very output a standard sphere, contradicting $B$. Hence $B$ never succeeds and the program halts exactly when $x\in A$. Computing $R_A$ only invokes the total map $F$. It does not wait for either of the two searches to finish.

Taking $A$ to be the halting set proves the claim. Even a machine that merely signals all negative instances and never signals a positive instance on this promise is impossible, since it would enumerate the complement of the halting set. Every output meets the promise, so the argument places no requirements on how the machine behaves elsewhere.

## Other targets and 2-knots

The same diagonal argument works for any computably enumerable violation that cannot occur in a positive output.

**Every fixed closed connected triangulated PL 4-manifold $N$.** Let $G=\pi_1(N)$. The source [constructs equal-Euler-characteristic outputs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L31-L54) with group $G*H$, where $H$ is perfect. The positive case is PL homeomorphic to $N$, and in the negative case $H$ contains a free group of rank two. The [Grushko step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L71-L83) rules out even a homotopy equivalence in the latter case.

For each finite group $D$, count all generator assignments satisfying the relators for each of the two presentations, for the output and for $N$. Signal a violation on unequal counts. This cannot happen on a positive output. After applying the diagonal argument, for every $D$,

$$
|\operatorname{Hom}(G,D)|
=|\operatorname{Hom}(G*H,D)|
=|\operatorname{Hom}(G,D)|\,|\operatorname{Hom}(H,D)|.
$$

The first factor on the right is finite and positive. Therefore all finite images of $H$ are trivial. All homomorphisms to finite groups factor through the projection $G*H\to G$. Finite-index normal subgroups are precisely pullbacks of those in $G$, so the projection induces an isomorphism of profinite completions. Recognition remains undecidable under this additional promise for every criterion [between PL homeomorphism and homotopy equivalence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L70-L73).

**Locally flat PL 2-knots in $S^4$.** The [input](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Knots.lean#L24-L48) contains ambient and subcomplex face sets and a rational placement. The placement gives a continuous bijection from a compact realization onto the standard sphere, hence a homeomorphism. To present the complement group, barycentrically subdivide and keep the full subcomplex on vertices representing nonempty ambient faces *outside* the knot subcomplex. This gives a deformation retract of the complement. Indeed the subdivided knot is full on the other vertices. A point outside it has positive total weight on the retained vertices. Multiply the other weights by $1-t$ and renormalize, for $0\le t\le1$. This stays in the same closed simplex and agrees on overlaps. The complement is connected on the reduction outputs by the [complement markings](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Triangulation/FundamentalGroup.lean#L28-L37) used in [both branches](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L119-L140).

The positive group is $\mathbb Z$, and the negative group contains a free group of rank two. For complement group $L$ signal a violation if $|\operatorname{Hom}(L,D)|\ne |D|$ for some finite group $D$. After diagonalization the counts agree with those of $\mathbb Z$ for every $D$. To see the precise consequence, subtract from each count the numbers of surjections onto each proper subgroup of $D$, counting actual subgroups. Induction on order gives identical surjection counts, since each homomorphism has a unique image. Hence all finite quotients are cyclic and every cyclic order occurs. The finitely generated abelianization of $L$ must have positive free rank. Rank at least two or nonzero torsion would give a quotient $(\mathbb Z/p)^2$ for some prime $p$, so the abelianization is $\mathbb Z$. Every finite image factors through it, giving the same profinite completion as the unknot.

Thus the [two PL unknot tests and all intermediate criteria in the source](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L97-L114) remain undecidable on these inputs. The [source describes the scope of its smoothing results](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/README.md#L28) explicitly. In particular the smooth-knot bridge via Wall is external to the Lean proof.

## The negative examples cannot all use the same group

There is even a computable sequence of pairwise nonisomorphic negative groups in each of the three constructions. Replace the first search in step 3 by a search for an isomorphism from the current output group to any of the output groups at $F(e,(e,j))$ with $j<x$. Isomorphism of finite presentations is semidecidable. Enumerate pairs of generator substitutions and certificates that each kills the defining relators and the two composites fix each generator. Each required word equality can be certified by a finite product of conjugates of relators or their inverses in the free group.

On input $(i,x)$ the violation search still cannot succeed. Inductively, all earlier outputs are negative. An isomorphism to one would force the program to halt, making the current group positive, which is impossible because positive and negative groups are nonisomorphic. Thus every output is negative, avoids every earlier isomorphism type and has exactly the stipulated finite-group data.


## Replaying the logic check

Run `lean +leanprover/lean4:v4.34.1 Diagonal.lean` from this directory. The [recorded output](Diagonal.log) lists no axiom dependencies for the three lemmas. Their hypotheses explicitly supply parallel and universal program simulation, the correctness of the original output family, and programs recognizing the specified search events. The formal conclusion selects an index within that family. Computability of the selected map follows separately by fixing the index in the computable original map. This check does not rebuild the upstream formalization.
