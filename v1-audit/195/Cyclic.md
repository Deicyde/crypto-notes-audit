# Note 195 · Can the regularity gap in finding 55 reach Theorem 1.2?

**No. We checked two proofs of the full theorem in Lean.** The original proof uses trace blocks. The second proof deletes the entire few-solutions module and uses only the regular covers allowed by the ring lemma. Both give the same [statement over every field of positive characteristic][main] and the same [refutation of the two predictions][conj].

There are three different conditions on a cover here. Confusing them would invalidate a step even for the new chains.

| Condition | Where it is needed |
| --- | --- |
| Normal in the auxiliary group $G$ | The [solution model on $G/N$][solution] and its identification with the matrix kernel |
| Normal in the grid group $H$ | The [matrix theorem][statement] and the [formal ring bound][ring] |
| A further cover of the ring, with no regularity requirement over the grid | The broader [illustration][idea] in [finding 55](../../additional-checks/Graph-covers.md) |

The original intersections $N_m\cap K_j$ are normal in $G$. The new intersections are normal in $H$ and **fail normality in $G$ at every nontrivial winding level**, as shown below. The Lean proof works directly on the matrix at these intersections. The earlier [arbitrary-cover argument](../../audit-dec27/ring195/README.md) is unnecessary for either proof of the main result.

## A second proof from the same matrix

Use the [paper's field and free rectangle generators][grid]. Write $d=2h$, $q=h^2$, and $\kappa(Y)$ for the normalized nullity of the original matrix over $\mathbb F_q[H]$ at $Y\triangleleft H$. Choose $A$ avoiding zero with $|A^c|=d+1$. Both parts have more than $d$ elements since $h\ge5$ implies $h^2>4h+1$. Define an integer homomorphism by

$$
w(\gamma_{ab})=[a\in A][b\in A],\qquad C_j=\ker(w\bmod p^j),\qquad Y_{m,j}=N_m\cap C_j.
$$

For $m\ge2$ and $j\ge0$, [Rings.lean](Rings.lean) proves the estimates needed for the two new chains

$$
\frac1{p^j}\ \le\ \kappa(Y_{m,j})\ \le\ \frac{(d+1)^2}{p^j}.
$$

* **Upper bound.** Each cyclic homomorphism is onto, by any rectangle inside $A\times A$. Apply the [upstream ring lemma][ring] directly at $Y_{m,j}$. Its normality hypothesis concerns $H$. The lemma works at every prime and does not require equally sized parts. At $q=64$ our split is 47 and 17.
* **Lower bound.** The [extension proof][many] gives a solution space of dimension at least $[H:N_m]$ at $N_m$. They lift injectively to $Y_{m,j}$, and the index increases by at most $p^j$. No independence of the two finite images is needed.
* **Limits.** All these intersections have $p$-power index. The kernels $C_j$ descend by integer divisibility. Taking $m=n+2$ and $j=n$ gives a residual chain with limit zero. Holding $j$ fixed gives a residual chain because the $N_m$ already have trivial intersection. The [monotonicity theorem][monotone] gives convergence there. Its limit is positive and can be made arbitrarily small by increasing $j$. Keep the original congruence chain for the limit at least one.

[Finish.lean](Finish.lean) supplies these witnesses before the original [matrix transport][transport]. The algebraic argument for [exact limits in an earlier cyclic construction](../../grid-covers/Exact.md) is stronger than the estimates needed here. The new replay uses neither its degree improvement nor any exact limit formula.

## Why the two normality assumptions really differ

The following is a written check of the **actual** $Y_{m,j}$ above, independent of the inequalities. Put $f=[\cdot\in A]$, $r=(q-1)^2$, and $j\ge1$. The intersection of all $G$-conjugates of $C_j$ is exactly the kernel of the map from $H$ onto its abelianization modulo $p^j$, a group of order $p^{jr}$.

To see this, assign ordinary integer weight $f(x)(f(y')-f(y))$ to a vertical step from $(x,y)$ to $(x,y')$ and zero to a horizontal step. These weights add under combining consecutive steps in one direction. On a closed walk from the origin they give a homomorphism agreeing with $w$ on every rectangle. Conjugating by a walk ending at $(c,t)$ moves the rectangle's starting point there. The approach and return cancel. Its weight is now

$$
(f(a+c)-f(c))(f(b+t)-f(t)).
$$

Over $\mathbb F_p$ all translates of $f$ form a basis of the functions on the additive group of the field. In the group algebra their generating element $v=\sum_x f(x)[x]$ satisfies $v^p=|A|[0]=-[0]$, since $px=0$ and $|A|=q-2h-1$. Thus $v$ is invertible. Subtracting the value at zero projects this basis onto the functions vanishing at zero. The products of the projected functions therefore span all functions on the $r$ nontrivial rectangles. A square minor invertible modulo $p$ remains invertible modulo $p^j$. This proves the claim about the common kernel over $\mathbb Z/p^j$.

If $Y_{m,j}$ were normal in $G$, it would lie inside that common kernel. Then $H/Y_{m,j}$ would have at least $r$ independent homomorphisms to $\mathbb F_p$. But its projection to $H/N_m$ has cyclic kernel. Restricting the homomorphisms to that kernel contributes at most one dimension, and those vanishing on the kernel factor through $H/N_m$. The [congruence calculation](Chain.md#a-zero-limit-does-not-imply-cofinality) bounds the total by $6\log_p q+1<r$. This is impossible.

In fact, even the paper's original terms $T=N_m\cap K_s$ contain a walk whose winding is prime to $p$. Otherwise $T$ would lie inside $C_1$ and hence, by normality in $G$, inside every conjugate of $C_1$. That would force $r$ independent characters on $H/T$. [The bound for both finite images together](Chain.md#a-zero-limit-does-not-imply-cofinality) is only $6\log_p q+(p-1)^2<r$. One winding prime to $p$ generates every cyclic quotient under consideration. Thus $[T:T\cap C_j]=p^j$, and the map

$$
H\longrightarrow H/N_m\times H/(H\cap K_s)\times\mathbb Z/p^j
$$

is onto. The [first two factors](Chain.md) already form a direct product. The third can be varied freely while holding both fixed. At $s=2$ this gives $[N_m:Y_{m,j}]=p^j$. The [index replay](chain_index.py) also checks the three factors simultaneously at $(m,s,j)=(3,3,1)$ over fields of order 64 and 81 with three cuts each. This independence concerns indices. It does not assume that solution dimensions multiply.

The alternative proof avoids silently replacing a nonnormal subgroup by its core, a procedure that [can change the limit](Review.md).

## Replay and scope

The [collector](collect.py) reads 49 distinct pinned files across the two runs. Lean checks both proofs in groups of modules, with the same 44 support files in both runs. The final two declarations are copied from [the beginning of Main.lean][conj]. Later corollaries and their additional imports are outside this replay. The alternative omits `Lueck.FewSolutions` and the shared trace module, adds `Lueck.Example.Ring`, and replaces the chain argument in `Lueck.Theorem`. Neither version modifies the theorem statements.

The [trace](Trace.lean) traverses proof values within the note namespace. Both final declarations reach all 62 selected dependencies in the [original run](Original.log) and all 65 in the [cyclic run](Revised.log). The 64 and 67 axiom checks use only the standard axioms. The accompanying [index](Chain.md), [power series](Series.md) and [change of field](Scalars.md) arguments are independent written checks. [The winding test](turns.py) checks the translated rectangles on 12,000 sample walks and invertibility for six cuts at $q=64,81$. See [output](turns.log).

Use Python 3.10+, Lean 4.34.1 and an absolute `LEAN_PATH` for the [pinned Mathlib][lake] and its dependencies. From this directory run

~~~sh
sh replay.sh /path/to/crypto-notes
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L19-L23
[conj]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L11-L32
[solution]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L19-L35
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L22-L36
[ring]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Ring.lean#L17-L80
[idea]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L3-L14
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L17
[many]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L51-L84
[monotone]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Monotone.lean#L57-L78
[transport]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L112-L142
[lake]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L5-L13
