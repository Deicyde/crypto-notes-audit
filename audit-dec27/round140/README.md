# Note 140 · The exact round bound in Theorem 9.1(c)

**The theorem holds.** Its $AB$ query bound is sharp. At that budget the exact worst-case round bound for the stated class is $h=\min(A,B)$. The [paper][paper] and the [formal statement][statement] promise $B$ rounds, which can be improved when $A<B$. These are separate worst cases. They give no counterexample to the published result.

In fact, if the only restrictions on the product are those of the theorem, allowing any larger finite query budget depending just on $A,B$ still cannot guarantee fewer than $h$ rounds. Two outputs already suffice for this obstruction. The size of the alphabet and the number of coordinates may grow with the budget.

## What the theorem requires

For each of a nonempty finite ordered set of labels, the left function has **support certificates** of size at most $A$. Once a certificate is fixed, the function stays nonzero, though its value can vary. The right function has [degree at most $B$][degree], meaning a sum of functions each depending on at most $B$ coordinates. Earlier left and later right functions may never be nonzero at the same point. No condition is imposed in the reverse order.

On a [leaf of the query tree][tree], a label is [active][active] if its left function is nonzero somewhere on the leaf and its right function is nonzero somewhere there. **The two points can differ.** The tree must output every active label, which implies there can be at most one. This asks slightly more than the paper's leaf count. The [source proof][source] supplies the output, and our separate proof derives the exact same proposition. Costs are worst-case, including inputs of probability zero. Repeated reads are charged every time. The paper assumes positive $A,B$. The formal proposition also permits zero, where a constant tree suffices.

| Question | Answer and evidence |
|---|---|
| Can either bound fail under the original definitions? | [Two independent choices of batches](upper/Upper.md) give the full separation condition with $AB$ queries and either $A$ rounds of width $B$ or $B$ rounds of width $A$. |
| Could all trees use fewer queries? | [A rectangular Boolean grid](grid/Grid.md) forces all $AB$ distinct reads on one input. Under a cap of $h$ rounds, some batch on that input must have size at least $\max(A,B)$. |
| Could all trees use fewer rounds? | [Two.lean](Two.lean) proves the opposite even for two labels and a finite budget fixed in advance. The exact query cost for each round limit is derived below. |
| Can one example force both extremes? | [With two labels](joint/README.md), needing all $AB$ queries implies one batch suffices. [Three labels](joint/three.md) can force $AB-h+1$ queries and all $h$ rounds at budget $AB$. Exact simultaneous equality for arbitrary ordered families remains unresolved here when $h>1$. |

The first row uses a feature of the [proof of part (c)][argument]. A certificate for the earliest surviving left function hits every relevant maximal monomial on the right. The argument also works in the other direction. A maximal monomial of the latest surviving right function hits every relevant certificate on the left. Reading it shortens all those certificates. No probability or full-support assumption is needed.

## The price of one fewer round

Take a full tree with $m\ge2$ children at each internal node and $h$ steps from root to leaf. Each coordinate gives the child to visit at one node. Start with the task of reporting the entire path. Each label's two functions are the indicator of following that path. It reads $h$ positions and supplies a certificate of size $h$.

Write $L(d)=1+m+\cdots+m^{d-1}$, with $L(0)=0$. For every positive round limit $r$, write $h=ar+b$ with $0\le b<r$. The **exact** minimum worst-case number of queries is

$$
F_r(h)=rL(a)+b m^a.
$$

For example, with $A=3,B=5$ and $m=14$, the three-step task takes three queries adaptively. It needs **16** with two rounds and **211** with one. The theorem's budget is 15. More generally $F_{h-1}(h)=m+h-1$ for $h\ge2$. Setting $m=q-h+2$ makes one fewer round cost exactly $q+1$. For $h=1$, any nonconstant answer needs at least one read.

1. [Batch.lean](Batch.lean) answers every freshly queried vertex by directing it to a child with the fewest newly queried descendants from this same batch. If a compatible path hits $d$ fresh vertices in the batch, its first hit and the $m$ child subtrees cost at least $1+mL(d-1)$ for $d>0$. This works even if the hits are far apart.
2. [Pointer.lean](Pointer.lean) uses this rule inside the actual parallel tree. Old answers persist. An unqueried path coordinate could be changed, so all $h$ must be seen. On one input the counts of new path hits add to $h$, and their $L$ costs add to at most the charged queries.
3. [Balanced.lean](Balanced.lean) minimizes that sum. The successive costs $m^d$ are nondecreasing, so the cheapest division uses pieces differing by at most one. The proof also covers unused rounds.
4. [Packets.lean](Packets.lean) constructs a matching query tree. To advance $d$ steps read all the next $d$ levels below the known prefix. The proof handles answer strings unreachable from that prefix and verifies the original leaf predicate. [Sharp.lean](Sharp.lean) constructs finite ordered label instances, including an explicit probability law.

## Only two outputs

Now allow an extra stop value at each vertex. Report just whether the path finishes all $h$ steps. On non-stopping inputs every visited coordinate must be read, because changing it to a stop reverses the answer. Conversely a tree that finds the entire path can treat a stop as child zero and then check whether it saw a stop along the path. Both directions preserve per-input query and round counts under the indicated maps of inputs. The same $F_r(h)$ is therefore exact with two outputs.

[Stop.lean](Stop.lean) sets the earlier left function to the indicator of stopping and the later right function to the indicator of finishing. The other two functions are constant one. A path certifies a stop. Summing the disjoint indicators of successful paths gives degree at most $h$ for finishing. [Lift.lean](Lift.lean) transports trees between alphabets and assigns outputs only when constant on each reachable leaf. [Two.lean](Two.lean) proves both simulations, the equivalence `two_profile` and the quantified worst case `two_sharp`. A point mass is used in the existence proof. The cost equality holds for arbitrary marginal laws in these examples.

## Reproduction and scope

Use Python 3.10+, elan, Lean 4.34.1 and the pinned Mathlib environment. Set `SOURCE` to the absolute path of the unmodified source checkout, then start in this directory.

~~~sh
review=$PWD
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake env sh "$review/all.sh" "$SOURCE"
~~~

[all.sh](all.sh) runs the four independent replays and compares their outputs with stored logs. The [path replay](replay.sh) uses [source.py](source.py) to copy the pinned definitions with smaller imports and adjusted section boundaries. It checks [51 reports](verified.log). The [upper bound](upper/verified.log) adds 11, the [grid](grid/verified.log) adds 14 and the [two-label dichotomy](joint/verified.log) adds five, giving 81 distinct reports. The last two runners include the 11 upper reports again. No original separating-tree bound is assumed. All four checks reject warnings and proof placeholders. The ordered selector constructions and their combined cost formulas are written proofs with independent finite checks. The analysis concerns deterministic query counts and the mathematical statement of part (c) only. It gives no time bound on constructing a tree.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/supports.tex#L5-L17
[argument]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/tex/supports.tex#L22-L41
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/DisjointSupports.lean#L55-L60
[active]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Statements/DisjointSupports.lean#L25-L38
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/Definitions/ProductSpaces.lean#L94-L128
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Degree.lean#L8-L20
[source]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/DisjointSupports.lean#L97-L103
