# Note 142 · Two four-spheres with the same face counts can require very different paths

**Verdict.** The paper and Lean agree on Corollary 7.3. The proof's auxiliary search can accept immediately on an input that takes a move to reach the stated target. That is intentional and does not weaken the corollary. Rechecking the reduction in Theorem 1.1 gives a stronger consequence.

For each total computable function $f$, at **every sufficiently large** $j\equiv3\pmod6$ there are two PL triangulations of the standard four-sphere with the very same numbers of vertices, edges, triangles, tetrahedra and four-simplices, and $j$ faces in all, including the empty face.

* One has a path to the boundary of the five-simplex on which the size decreases at each step.
* From the other, **every** such path must visit a triangulation with more than $f(j)$ faces. No limit on the number of moves is imposed. This lower bound applies even if the path may stop at the first complex meeting the weaker test used in the proof.

The common five counts can be fixed as a computable function of $j$ alone, before choosing $f$. The threshold and the hard example may depend on $f$. For a bound on **intermediate** sizes alone take the cap $\max\{j,63,f(j)\}$, so neither endpoint of the path to the boundary could cause the excess. The same pair then cannot be joined under this cap, since a path to the easy member could continue downhill. Counting only nonempty faces subtracts one from all sizes and shifts the admissible residue to 2.

This is a deduction from the source and the prior [face-count comparison](../../v1-audit/142/README.md). It supplies no new defect number or claim of priority. [Nabutovsky and Ben-Av, Proposition 1](https://arxiv.org/pdf/hep-lat/9208014#page=3) give the earlier unrecognizability argument for the absence of a recursive move bound. The exact-size argument below uses the stronger universal reduction, beyond undecidability alone.

## Which guarantee does the search provide?

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/manifolds.tex#L92-L100), [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L75-L80) and [final theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L108-L109) concern a bound for all PL triangulations of the standard sphere. [WithinMoves](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L52-L61) allows stopping after at most the stated number of moves at a copy under [a permutation of the vertex names](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Definitions/Complexes.lean#L26-L34). The target has $2^6-1=63$ faces.

[HasApex](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/BistellarMoves.lean#L72-L95) only asks for a vertex $v$ such that every pair $i,j$ in any one face also spans a face together with $v$. Subdivide one facet of the target by coning its boundary to a fresh vertex. All five old vertices of that facet work as $v$. All old triangles remain, and pairs involving the new vertex use only the subdivided facet. This gives **93 faces and immediate search success**. Zero actual moves cannot suffice because a relabeling preserves the number of faces. One inverse move suffices.

There is no use of the false converse. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/BistellarMoves.lean#L185-L213) needs success on spheres given the hypothetical bound, and simple connectivity on success. [Edge labels](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/BistellarMoves.lean#L35-L78) that are trivial after a move are trivial before it. An apex trivializes the labels, so this argument works for any actual path ending at an apex, even if no size bound is prescribed. The [search proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/BistellarMoves.lean#L116-L123) implements that induction. A vertex can be new only when the inserted simplex is a singleton, since every proper subset of it is already present. The [fresh-name argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/BistellarMoves.lean#L130-L183) therefore loses no successful path.

## Exact sizes and matching the five counts

In a move with sides $A,B$, write $a=|A|$ and $b=|B|$. The [finite search predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/BistellarMoves.lean#L22-L31) requires the faces $(A\cup B)\setminus\{v\}$ for every $v\in B$, forbids faces containing $B$, and confines all cofaces of $A$ to $A\cup B$. By downward closure this is precisely the link condition. [Faces.lean](Faces.lean) checks both directions, closure of the output and the inverse swap in a pointwise set translation. Compare [upstream symmetry and existence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Sanity.lean#L142-L166).

The old maximal faces at $A$ have $a+b-1$ vertices. A closed PL four-manifold is pure, hence $a+b=6$. The two patches have a common subdivision obtained by starring $A$ on one side and $B$ on the other. Both give the cone over $\partial A * \partial B$, attached identically along that boundary. This also covers singleton sides, with a vertex rename. Thus these local changes preserve PL type. See the source's [vertex links](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Consequences/Combinatorial.lean#L378-L401) and [two facets per tetrahedron](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Homology/Walls.lean#L109-L114).

Exactly $2^b-1$ faces containing $A$ disappear and $2^a-1$ containing $B$ appear. The net change $2^a-2^b$ is at most 30 in absolute value. Two operations always available are as follows.

1. Subdivide a facet $F$ with a new vertex $z$. This adds 30 faces, one vertex and five edges.
2. Do that subdivision, then choose an original tetrahedron $T\subset F$. Its other incident facet before subdivision was $T\cup\{w\}$ with $w\notin F$. The new link of $T$ is exactly the two isolated vertices $z,w$, and the edge $zw$ is absent. Swap $A=T$ with $B=\{z,w\}$. This second move adds 12 faces and that one edge. The two moves together add 42 faces, one vertex and six edges.

Write $v,e,t,r,s$ for the five counts. The Euler characteristic, tetrahedron incidences and the sum of Euler characteristics of the vertex links give

$$
v+t+s=2+e+r,\qquad 2r=5s,\qquad 2e+4r=3t+5s.
$$

They determine $t,r,s$ from $v,e$. For $m=1+v+e+t+r+s$ the resulting formula is

$$
m=63+12e-30v=63+30u+42w,\qquad u=6v-e,\quad w=e-5v.
$$

The two operations increment $u,w$ respectively, leaving the other coordinate fixed. These coordinates may start negative. For an admissible target $j\ge207$, put

$$
g=\lfloor(j-207)/72\rfloor,\qquad R=(j-63-72g)/6,\qquad
b=(3R\bmod 5),\quad a=(R-7b)/5.
$$

Here $R\ge24$, $0\le b\le4$, and $R-7b$ is divisible by five and at least $-4$, so $a$ is a nonnegative integer. Set $U=g+a,\ W=g+b$. Then $63+30U+42W=j$. For any starting sphere with $m$ faces, the sufficient condition $j\ge P(m)=207+432m$ gives $g\ge6m$, dominating both starting coordinates. Apply the two operations $U-u$ and $W-w$ times. All sizes increase to $j$. The endpoint has $v=U+W,\ e=5U+6W$, independent of the start. Applying this to the standard boundary and reversing gives the easy member.

## Why every sufficiently large admissible size works

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/intro.tex#L13-L19) supplies a computable output for each fixed presentation. Its [formal specification](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean#L36-L42) and [construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean#L60-L69) separate the PL sphere from a manifold whose fundamental group contains a free group of rank two. Use the [fixed universal presentation and word map](../../proof-scope/Promises.md#why-all-outputs-can-meet-the-extra-promise) for the enumerable relation “program $e$ halts on input $(e,n)$.” This gives a total computable complex $D(e,n)$, always a closed connected triangulated homology four-sphere. It is a PL standard sphere exactly in the halting case. No decision about halting is needed to produce its faces.

Let $C(X,t)$ mean that a path from $X$ to **any** complex with an apex stays at or below $t$ faces, endpoints included. This is a different search from the source's depth-limited search. It is decidable. Reject immediately if $X$ is too large. A complex of size at most $t$ has at most $t$ vertices, since each singleton is a face. Enumerate all downward-closed families of size at most $t$ on $t$ names, up to permutations. For each representative test both sides of every move on those names plus one spare. Discard oversized outputs and normalize again. The spare is enough by the singleton observation above. Every path projects to this finite graph, and a path in the graph lifts by transporting each next move along a relabeling and choosing a fresh natural number when necessary. Finite bijections of vertex sets extend to permutations of the naturals. The apex predicate respects relabeling. Thus ordinary finite reachability decides $C$. Success on $D(e,n)$ forces the halting case by simple connectivity. No recognizer for arbitrary four-manifolds is assumed.

Fix $f$ and let $|X|$ count all faces. Define computable bounds

$$
B(n)=n+1+\max_{0\le e\le k\le n} P(|D(e,k)|),\qquad
T(n)=\max_{0\le j\le B(n+1)}\max\{j,f(j)\}.
$$

Take a program with index $p$ which, on input $(e,n)$, halts exactly when $C(D(e,n),T(n))$ is false. The program receives $e$ as ordinary input. Only now specialize to $e=p$. If a capped path existed, the reduction and soundness would force the program to halt, contradicting its test. Consequently $D(p,n)$ is a standard sphere and has no such path for **every** $n$.

For $j\ge B(p)$ choose $n\ge p$ with $B(n)\le j<B(n+1)$. The increasing, unbounded sequence $B$ ensures such an interval exists. Since $P(|D(p,n)|)\le j$, pad that sphere to the prescribed profile. A path from the result under $f(j)$ would extend the padding path to one under $T(n)$, a contradiction. Also require $j\ge P(63)$ for the easy member. The hard sphere can be generated effectively for each fixed bound, by fixing this program and taking the first available choices of facets. A single computable selector cannot work against every bound, since one could search for a path for each of its sphere outputs and record its peak.

For the corresponding **move-count** claim, apply the result to the cap $j+30 f(j)$. A path of at most $f(j)$ moves would fit. Existence of some path uses Pachner's theorem, as explicitly [cited in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/tex/manifolds.tex#L92-L95) and [excluded from the upstream formalization](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/README.md#L30). Neither the negative bound argument nor the source's proof requires the connectivity theorem.

## Replay and scope

From the audit root, with Python 3 and Lean 4.34.1 installed, run

~~~sh
sh audit-dec27/peaks142/replay.sh /path/to/crypto-notes
~~~

[Replay](replay.sh) checks the pinned checkout, compiles [Faces.lean](Faces.lean) and [Peaks.lean](Peaks.lean) against Std with warnings as errors, and compares [20 dependency reports](expected.log). The latter file checks the count identities, uniqueness, exact integer padding, capped path concatenation, size intervals, the conditional diagonal argument and the length implication. The program index, reduction, graph decision procedure, geometric realization of the two operations, and topological inputs are justified in writing. The files do not import the original topology library or formalize those inputs. [The finite check](check.py) matches three original definition blocks, exercises all 30 ordered facet pairs in two labelings, verifies the 93-face distinction and repeats the operations for 40 consecutive admissible gaps. Its [log](check.log) is separate from the general proofs.
