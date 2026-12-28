# Note 159 · A single linear test detects the exact number of random draws

**[Finding 14][finding] concerns Corollary 8.4. [Theorem 1.1][main] passes this check.** In one example at the theorem's actual width, the abstract program guarantee allows **one draw**. Matching the expected rank of the explicit random program exactly requires **196,608 draws** in the worst case, even for a single linear scalar test. Neither the exact law nor its reduced denominator is a requirement of Theorem 1.1.

## Which result fixes the random experiment?

For $n\ge1,d\ge2,a\ge1,0<\delta<1$ over an infinite field, [Theorem 1.1 in Lean][theorem] says that for every allowed matrix $N$ some degree-$d$ form of width at most $W=96\kappa nd^6$ attains at least $(1-\delta)R(N)$. The [definitions][defs] compare it with *every* target after choosing the witness. Ranks are bounded integers and the zero form exists, so this gives exactly the stated maximum, including when the maximum is zero. The [proof][proof] uses amplification and addition of widths. It makes no promise about independent draws, a grid, or a common distribution. The [previous check](../barrier159/README.md) addresses how far a common distribution can go.

The [paper's later corollary][paper] concerns specific parameters. Lean gives [two statements][both].

* `RandomProgram` uses [a fixed product of square matrices][program] for every positive integer width $w\ge\lfloor W\rfloor$. Each edge coefficient is sampled independently from the same finite nonempty set $A$ of size $B$. The [proof][random] first obtains a witness from Theorem 1.1, writes it using those parameters, then averages. The guaranteed fraction is $(1-\delta)(1-ad/B)$.
* `RandomParameters` uses an [existential family][family] with coefficient degree at most $d+1$ in its parameters. It guarantees $(1-\delta)(1-a(d+1)/B)$ with no specified parameter count or placement. This includes an abstract program clause alongside the other models. The [disclosure][disclose] singles out the additional explicit program theorem.

The loss in the lower bound uses the side length $B$. The exact rational **expectation** can have a much larger denominator.

## How many draws reproduce the explicit program?

Take rational coefficients and $A=\{0,\ldots,B-1\}$ with $B\ge2$. Count independent uniform draws from this grid, allowing arbitrary deterministic processing, including early stopping. A simulator must return a form whose rank has the same expectation, or just return the rank bit with the same law. There are no other random coins. This is an exact simulation question, with no restriction on computation time.

The formal product has $ndw^2$ coefficient slots. Its $(0,0)$ entry uses only the first row of the first factor and first column of the last, plus every interior slot. Thus

$$K=n(2w+(d-2)w^2)$$

draws suffice to reproduce the entire law. Take the one-entry test

$$N(f)=\left[\sum_{|\alpha|=d}\operatorname{coeff}_\alpha(f)\right].$$

The [matrix definition][defs] permits affine entries too. Here the test is genuinely linear. Summing only over the finitely many degree-$d$ monomials makes this a polynomial in the formal coefficient coordinates. It evaluates homogeneous outputs at all ones and has maximal rank one.

Each edge at that point is a sum of $n$ nonnegative digits. Rank is one exactly when a path from source to sink consists of nonzero edges. Let $H$ count successful assignments to the $K$ slots.

* If any internal vertex is unreachable, take the first such vertex in a fixed order. Increment one fixed outgoing digit there modulo $B$. Reachability does not change, so the same digit is selected at each step. These successful assignments occur in groups of $B$.
* Otherwise every nonsource vertex including the sink is reached. Each must have a nonzero incoming block. For a vertex with $p$ predecessors there are $B^{np}-1$ choices, independently since incoming blocks are disjoint. Their product is $(-1)^{(d-1)w+1}$ modulo $B$.

Hence $\gcd(H,B)=1$ even for composite $B$. The expected rank $H/B^K$ has reduced denominator $B^K$. Padding any procedure using at most $k$ draws after it stops gives $B^k$ equiprobable seeds. Exact agreement forces $k\ge K$. This bound concerns the worst case, not expected running time or approximate sampling.

### What the count proof checks

[Count.lean](Count.lean) uses an independent recurrence allowing arbitrary positive hidden widths. With $r$ of $p$ current vertices reachable and next width $w$, the outgoing digits from unreachable vertices contribute $B^{n(p-r)w}$ assignments. Each next vertex is either unreached in one way on the remaining digits, or reached in $B^{nr}-1$ ways. Sum over subsets, continuing with their cardinalities. For the last column use $B^{n(p-r)}(B^{nr}-1)$ successful assignments.

The proof checks that successful and unsuccessful counts sum to the full seed count, missing vertices give multiples of $B$, the full starting count is coprime to $B$, and equal fractions force the draw bound with the stated $K$. The identification with the square product, the path interpretation, the cycle proof and the padding of adaptive draws are written arguments.

## One parameter versus 196,608

Take $n=1,d=2,a=1,\delta=1/2$ over $\mathbb Q$. Then $\kappa=16$ and $w=W=98{,}304$. At $B=8$ the explicit program uses $19{,}327{,}352{,}832$ square slots but only $196{,}608$ effective ones. Each of the $w$ disjoint two-edge paths fails in $15$ of $64$ cases. The expected rank is $1-(15/64)^w$ with denominator $2^{589824}$.

In contrast, $t\mapsto tx^2$ uses one grid draw and satisfies the abstract clause for **every** matrix and grid. It covers the full one-dimensional form space over $\mathbb Q$, always has width one and has parameter degree one. The [grid lemma][grid] gives the fraction $1-a/B$ when positive, more than required. Nonnegative ranks suffice otherwise. Zero parameters cannot work. A fixed output $cx^2$ fails the allowed affine test $[\operatorname{coeff}_{x^2}-c]$ on a sufficiently large grid. On the eight-element grid the one-draw family has expectation $7/8$ on our linear test. The explicit and abstract lower bounds are $3/8$ and $5/16$ respectively. This distinction leaves both guarantees intact.

**Endpoints.** [Standing assumptions][standing] exclude $n=0$ and $d<2$. For a single layer the two endpoints coincide and only $n$ slots matter. Zero layers give the identity matrix. Width zero is excluded by the `NeZero` instance and the selected endpoints. A singleton grid takes no random draws and the empty grid is excluded. Width one also satisfies the counting argument, though it falls below the theorem's sampling width.

## Replay

Run `sh replay.sh /absolute/path/to/crypto-notes` here with Python 3 and elan for Lean 4.34.1. The optional path enables a digest check of the upstream definition file. The [finite comparison](check.py) exhausts nine small square examples, including excluded endpoints, then checks 1,080 congruences and the actual-width arithmetic. The 13 [Lean reports](expected.log) and [finite results](check.log) are compared separately. [Combined output](verified.log). This standalone proof imports Std and does not rebuild the upstream project.

[finding]: ../../theorem-examples/README.md#note-159--different-samplers-can-have-disjoint-outputs
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/intro.tex#L9-L30
[standing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L14-L21
[theorem]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L83-L86
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L23-L54
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Programs.lean#L116-L132
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/tex/limits.tex#L57-L66
[both]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Statements.lean#L227-L237
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L93-L105
[random]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Programs.lean#L74-L79
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean#L188-L200
[disclose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/README.md#L58-L64
[grid]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000159-rank-method-barrier/lean/RankBarrier/Limits/Grid.lean#L59-L75
