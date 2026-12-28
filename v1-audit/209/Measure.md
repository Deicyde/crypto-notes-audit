# Note 209 · Can a finite law preserve the exact error probabilities?

**Yes, even when the error events are nonmeasurable.** In [the arbitrary-space version of Theorem 1.2][statement], a finite law can match the outer probability of making **at least one** error on any specified set of inputs, simultaneously for all such sets. It can fail to match the outer probability of **all** those errors by as much as $1/3$, already for affine polynomials on two bits. [The proof][main] needs only an upper bound at each individual input. The stronger joint requirement is absent from [the paper][paper] and [the formal definition][degree].

## Why exact pointwise transfer works

Write $E_x$ for the event that the polynomial is wrong at input $x$. The [Lean proof][hull] chooses a measurable superset $H_x$ of the same outer probability. A measurable subset of $H_x$ disjoint from $E_x$ must have measure zero, since otherwise it could be removed to shrink the superset. Thus every union of the $H_x$ has measure equal to the outer probability of the corresponding union of the $E_x$. Indeed, any measurable cover of that union of errors misses only a null part of each participating $H_x$.

Partition the space by the finite list of memberships in the $H_x$. Write $S$ for the inputs whose hulls contain a given cell. In any positive-mass cell, for **each** marked input $x\in S$ there is an outcome of degree at most $d$ making that error. Otherwise, after removing the null set of degree violations, the cell contradicts the preceding property of $H_x$. No outcome in the cell errs outside $S$.

Lean selects one degree-compliant outcome per cell, which suffices for domination. To obtain equality take one witness per marked input, with polynomials $P_1,\ldots,P_s$. Use the following affine version of [the union argument][union].

$$
Q(t)=P_1+\sum_{i=2}^s t^{i-1}(P_i-P_1).
$$

At each marked input the difference from the target is a nonzero polynomial in $t$, by its constant term or the coefficient for a witness. At every unmarked input it is identically zero. At most $s(s-1)$ choices of $t$ are excluded. Characteristic zero provides enough distinct integers. Use one such $Q(t)$ of degree at most $d$ in the input variables, or any degree-compliant representative if $S$ is empty. Giving it the cell's mass realizes the claimed probabilities.

## The sharp limit on simultaneous errors

Take $N=2^n$, $d<n$ and $2\le k\le N$. For any fixed $k$ inputs and any finite polynomial law preserving every error union, the probability of **all** $k$ errors exceeds the original outer probability by at most

$$
r=\min\left(\varepsilon,\frac{N\varepsilon-1}{k-1}\right).
$$

Inclusion-exclusion on the finite law forces that probability to be the measure of the intersection of the $k$ hulls, which contains the actual intersection. It is at most $\varepsilon$. Also every draw misses at least one input because OR has degree $n$. The expected number missed is at most $N\varepsilon$, and on the stated intersection it is at least $k$. This proves the other bound.

The bound is attained at $d=n-1$ for **every** $\varepsilon$ in the [theorem's range][range]. Use the [polynomials $P_z$ that miss just vertex $z$](README.md#the-lower-endpoint-and-the-output-convention). At $r=0$ take the ordinary uniform law on these polynomials. Otherwise put one outcome for each of the $k$ selected vertices in a single measurable atom of mass $r$, with no measurable proper nonempty subset of that atom. Fill the remaining mass with separate singleton atoms carrying the same kind of polynomials. Their capacities are $\varepsilon-r$ at each selected vertex and $\varepsilon$ elsewhere. These sum to $N\varepsilon-kr\ge1-r$, so scaling them proportionally works. No outcome misses two inputs. Yet all $k$ hulls meet on the whole grouped atom. Averaging its $k$ polynomials gives a single polynomial missing exactly those $k$ inputs.

For two bits, take the four polynomials $1,y,x,x+y$, missing $00,10,01,11$ respectively. Group the first two outcomes and assign each of the three atoms mass $1/3$. A law preserving every error union must miss both $00$ and $10$ together with probability $1/3$, although the original intersection is empty. The new polynomial $(1+y)/2$ realizes the two errors together. No choice among the four original polynomials can do so.

[Python](measure.py) verifies the degree and errors of each averaged polynomial, then checks every subset of inputs in 1,500 examples on two and three bits. Run `python3 -I -B measure.py | diff -u measure.log -` to reproduce the [log](measure.log). The general probability argument is written.

[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Statements.lean#L27-L36
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Main.lean#L14-L23
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L9-L13
[degree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Definitions.lean#L29-L38
[hull]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/lean/OrDegree/Sanity.lean#L87-L113
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/facts.tex#L24-L26
[range]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000209-or-probabilistic-degree-real/tex/intro.tex#L27-L30
