# Note 170 · A complete system can separate two depth thresholds

**The first depth with any proof and the first depth with polynomial proofs can be prescribed independently, subject to their order and the five-level minimum for efficiency.** This checks the system dependence of [Theorem 12.1, its upper-bound counterpart and the separation][results]. I found no error in those statements or the earlier [depth](../../v1-audit/170/Threshold.md) and [rectangle](../../v1-audit/170/Rectangles.md) arguments.

Fix $q\ge2$. Consider the [counting contradiction][count] for $N>q$ with $q\nmid N$. Each Boolean variable selects a $q$-set of points, and each point must be covered exactly once. Fix any two integers $1\le h\le D$ with $D\ge5$. There is **one fixed complete system** with MOD gates of modulus $q$ in which the least symbol count behaves as follows.

| Allowed depth $d$ | Refutations of $\mathrm{Count}_q^N$ |
|---|---|
| $d<h$ | None |
| $h\le d<D$ | $2^{\Theta_q(N)}$ symbols |
| $D\le d$ | Polynomially many symbols suffice |

The system is chosen before $N$. Constants can depend on the fixed system. Even when $h=1$ and $D=20$, the intermediate exponential bound holds all the way through depth 19, including depths that admit the automatic counting axioms. If $h=D$ the middle range is empty.

## What the source actually promises

[The paper][paper] and [Lean][results] put the fixed system **before** its efficient depth. For the upper bound one may choose a different constant depth for each complete system. [Simulation][sim] also permits a new fixed depth. The construction below shows why replacing those quantifiers by a single depth for every complete system would change the answer. [The separation proof][incomp] uses only the given order of quantifiers and still works.

There is a precise consequence for [same-modulus simulation][same]. For any prescribed nonnegative integer $K$ there is a pair of complete systems where the least additive depth overhead for polynomial simulation is **exactly $K$**. Both systems admit depth-one refutations of these counting contradictions. The argument below gives the upper bound for all clause inputs and the lower bound on the counting family.

The [syntax][syntax] charges no depth for negation, but negation breaks a flattened run of like gates. For the [step axiom][step] with argument prefix $L$ and final argument $A$, [Track.lean](Track.lean) proves the exact depth
$$
\max\bigl(5+\max_{B\in L}\operatorname{depth}(B),\ 4+\operatorname{depth}(A)\bigr)
$$
with empty maximum zero. In particular no step fits below five. The [earlier proof](../../v1-audit/170/Threshold.md) then erases gates too wide to occur in the fixed rules and expands bounded gates by truth tables. This works because substitution changes the arguments of a gate without changing its arity. Through depth four there are at most four such expansions along a path. The translation has constant size overhead and depth at most eight. Applying Theorem 12.1 with a prime not dividing $q$ excludes polynomial size. The other direction there gives a fixed complete system $H$ with polynomial proofs at depth five. We use that written construction as an input.

## Why ordinary resolution needs exponentially many lines

Write $N=qn+a$ with $1\le a<q$ and put $m=n+a$. Keep $m$ individual points as rows and divide the remaining $(q-1)n$ points into $n$ fixed groups of $q-1$ points, the columns. Set a variable to false unless its block consists of one row and one whole column group. The surviving variables are the cells of an $m$ by $n$ board. The restricted [input][count] is exactly [ontoFPHP][board], up to redundant copies. Row and column clauses require a partner for every vertex. Two cells sharing either endpoint cannot both be true. This is why a direct application of the earlier one-sided lower bound would need extra justification.

Restrictions never increase [resolution length][resolution]. Discard satisfied lines and delete false literals. If the pivot is fixed and the conclusion survives, the premise with false pivot literal survives and suffices by weakening. If the pivot is unset, both premises survive. Input weakening is allowed as well.

**Both sides of the board matter.** For a board with at least $r$ rows and $r$ columns let $u=\lfloor r/2\rfloor$, with $r\ge2$. In a clause call a vertex busy if it occurs on a negative cell literal or on at least $u$ distinct positive cells. Count rows and columns together. Some line in every refutation has at least $u$ busy vertices.

Otherwise walk backwards from the empty clause. Maintain a matching covering all busy vertices, with each matching edge touching a busy vertex. No chosen cell may occur positively in the clause, and the matching must falsify all its negative literals. It has at most $u-1$ edges. At a resolution, cover each as yet unmatched endpoint of the pivot in turn. Each has fewer than $u$ forbidden positive neighbors, and even at the second choice at most $u$ partners are occupied. Since $2u-1<r$, a legal partner exists. No old negative can become true, since both endpoints of every negative were already covered. Follow the premise whose pivot literal is false. Only the pivot endpoints can have become newly busy. Remove matching edges touching no remaining busy vertex. Weakening only requires this removal step. No input can be reached. A positive row or column requires a match at its busy vertex, and a collision clause would require two matches at one vertex to be false.

Now choose a uniform partial matching of $\lfloor n/2\rfloor$ edges. Fix each chosen cell true and all other cells in its row or column false. What remains is again an onto board, with $r=\lceil n/2\rceil$ columns and $r+a$ rows. Consequently some original line survives with at least $u$ busy vertices at this same threshold. Deleting literals cannot increase their number.

For each candidate line fix $\lfloor n/16\rfloor$ busy vertices on the same side, possible for all sufficiently large $n$. Expose their matching status and partner in sequence. Given the preceding exposures each is matched with probability at least $1/8$, since at most $2n$ vertices lie on its side and at least $\lfloor n/2\rfloor-\lfloor n/16\rfloor$ matches remain. Conditional on a match its partner is uniform among unused opposite vertices. A negative literal is made true by every partner except possibly one. For a busy vertex with only positive literals at least $u-\lfloor n/16\rfloor\ge n/8$ suitable partners remain for large $n$. Thus the conditional chance of satisfying the line via this vertex is at least $1/128$. For the line to survive, all these tests must fail. A union bound forces at least $(128/127)^{\lfloor n/16\rfloor}=2^{\Omega_q(N)}$ lines.

There is also a consequence for **every fixed system at depth one**, whatever the modulus. The [earlier depth-one translation](../../v1-audit/170/Rectangles.md) takes an $S$-symbol refutation of a clause input to $O(S^2)$ resolution lines. Its translation uses only the rule syntax and the fact that inputs are clauses, so it applies to this input too. The resulting lower bound is $2^{\Omega_q(N)}$ symbols.

## A matching upper bound from crossing blocks

For each subset $S$ of points with $q\nmid |S|$, derive the clause $C_S$ containing all variables whose block meets both $S$ and its complement. Work in increasing subset size. Choose a point $z\in S$ and start with its positive input. For each block $B\subseteq S$ containing $z$, the earlier clause $C_{S\setminus B}$ is available. Each of its terms either crosses $S$ or meets $B$ and thus conflicts with $X_B$. Resolve away the latter terms using the binary conflicts and weaken to $C_S\lor\neg X_B$. Use that clause to eliminate $X_B$ from the point clause. After all internal blocks are eliminated, weakening gives $C_S$. This also works for $|S|<q$ without any eliminations. The final clause for all points is empty.

There are at most $2^N$ states and polynomial work per state for fixed $q$. This gives $2^{O_q(N)}$ lines of polynomial width. It also gives an exponential upper bound in symbols in a fixed system at depth one, as detailed next.

## A complete system with two adjustable depths

Write $[C]=\neg\neg C$. Choose the following finite set $G$ of ordinary sound schemes.

* From a plain $A\lor B$ infer $[A\lor B]$. Every input here has at least two literals.
* On bracketed disjunctions use weakening, exchange, contraction and both directions of associativity. Include each rearrangement under one additional common disjunct. The rules preserve or enlarge the set of disjuncts. By rotations at the root one can expose any subtree as a child, with its siblings accumulated on the other side. Thus a local rearrangement and the inverse rotations give polynomial-cost reordering, grouping and deduplication.
* From $[X\lor A]$ and $[\neg X\lor B]$ infer $[A\lor B]$. Include the two cases with one side a unit and the case $[X],[\neg X]\vdash0$.

These schemes implement the preceding resolution proof using only depth one. Crucially, they apply under **arbitrary** formula substitution. In particular $X$ could be an OR which flattens into several disjuncts on the positive side.

For the converse track a genuine resolution **subclause** for each bracketed line. A plain OR can only be an input. The [automatic axioms][step] have top forms MOD, negated MOD or AND. None is a plain OR, a double negation or the false constant. Rearrangements and weakening preserve a subclause witness. In a cut, if the negative premise's witness already lies in the target, keep it. Otherwise it uses $\neg X$ as an actual literal, so $X$ is a variable. Resolve the witnesses on that variable, using [the allowed premise inclusions][resolution]. This also covers a missing positive pivot by weakening. False requires the empty witness. Hence at most one resolution line is needed per proof line. The argument allows the use of the step axioms even when depth is large.

Finally let $T_0=1$ and $T_{j+1}=1\land\neg\neg T_j$. This is closed, true, free of MOD gates, and has depth exactly $j+1$. Supply $T_h,T_D$ as axioms. Add $T_h$ as an extra premise to each rule of $G$ and $T_D$ to every ordinary rule of $H$. The automatic MOD axioms remain unchanged. The new system is complete because it can prepend the single $T_D$ line to any MOD-free derivation in $H$. Below $h$ neither group of rules can be used. Before $D$, only the first group and the two closed axioms need be considered in addition to inputs and automatic axioms. The closed axioms have top AND, so the subclause argument applies. At depth $D$ a single extra line makes the depth-five proofs in $H$ available.

## Exact cost of simulation between two complete systems

Use the same $G,H$ in both systems, with one extra rule in $G$ supplying the closed tautology $T_5$. Like every other early rule it requires $T_1$ after the construction. This extra top-level AND satisfies the `gate` case of `Pattern` and therefore preserves the lower bound. Set $(h,D)=(1,5)$ in the source and $(1,5+K)$ in the target.

* For $d<5$ copy the source refutation verbatim. It cannot contain $T_5$ or invoke a late rule.
* For $d\ge5$ start the target proof with $T_1$, then $T_5$ using the extra early rule, then $T_{5+K}$. Replay every input, automatic axiom and early inference. The source axiom $T_5$ is available, including for any other use it has in the proof. At each late rule replace only the extra premise $T_5$ by $T_{5+K}$. This works for every input and uses depth at most $\max(d,5+K)\le d+K$. The added symbol count is constant, which fits the [formal polynomial cost][sim] by taking the exponent and additive constant sufficiently large.
* For $K>0$, an additive overhead smaller than $K$ would take depth-five polynomial proofs of the counting family to depth strictly below $5+K$. Both the original proofs and the CNFs have polynomial size in $N$ for fixed $q$, whereas every target proof at such a depth requires exponentially many symbols. Taking $N=qj+1$ gives arbitrarily large contradictions.

This is a comparison of two fixed systems. It leaves the [proof of incomparability for distinct primes][incomp] intact and shows that a uniform additive constant for all complete systems even at one modulus would fail.

## Evidence and limits

[Track.lean](Track.lean) proves the step depth, clock properties and derivation transfer (`transfer`) for systems satisfying the explicit rule-shape condition `Used`. [Pad.lean](Pad.lean) builds the combined system. It proves impossibility below $h$ (`absent`), the resolution transfer below $D$ (`post`), preservation of completeness (`complete`), and the exact cost of carrying over a proof from $H$ (`later`). These proofs use the pinned proof-system definitions. [The extractor](extract.py) narrows only the Mathlib import. The choice and verification of the finite early schemes against `Pattern`, the earlier depth-five construction, the matching argument and the general subset construction are by hand.

[boards.py](boards.py) constructs and checks ordinary resolution derivations for nine instances, compares the first restriction with the full onto board, and tests for surviving busy lines over all partial matchings of the specified size on those boards. For boards with a single remaining column the finite test uses threshold one. These small cases do not estimate the asymptotic rate. See [boards.log](boards.log).

## Replay

Use Git, elan with Lean 4.34.1, Python 3.10 or later, and Mathlib at the [upstream revision][lake]. With that Mathlib build available, run the following from its project directory. Supply absolute paths to the audit folder and upstream checkout.

```sh
lake env sh /path/to/crypto-notes-audit/audit-dec27/depth170/replay.sh /path/to/crypto-notes
```

[The runner](replay.sh) retrieves the pinned source files, compiles the three shared modules, the proof-system definitions and both checks in a temporary directory, rejects warnings and compares the 17 axiom reports with [Track.log](Track.log) and [Pad.log](Pad.log). It then compares the finite enumeration against [boards.log](boards.log). It does not rebuild the rank lower bound or the full Mathlib development.

[same]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Sanity/Reckhow.lean#L128-L169
[lake]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L5-L13
[results]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L44-L56
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/moduli.tex#L7-L20
[syntax]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L41-L73
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L91-L126
[sim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L136-L146
[incomp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Incomparable.lean#L8-L29
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Principles.lean#L35-L40
[board]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Principles.lean#L20-L33
[resolution]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Resolution.lean#L10-L19
