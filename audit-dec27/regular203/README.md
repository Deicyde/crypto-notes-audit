# Note 203 · Changing the generator can double the minimum distance

**Fix both fields and the local rate. Changing only the generator can change the minimum weight from two to four.** This happens at arbitrarily large lengths in the family of [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/intro.tex#L13-L21). Its footnote says “There are some parallel edges”. Parallel edges are possible, but some admissible generators give none. The [formal theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L17-L35) makes no such requirement on the projective line.

Take $F=\mathbb F_5[u]/(u^2-2)$, $q=25$, $h=5$ and $K$ of degree $n=24\cdot2^r$ over $F$ for any integer $r\ge0$. Choose $z$ as a root of $Z^n-a$. At local dimension $k=24$, both choices give length $|K|+1$ and dimension $|K|+1-2|K|/25$.

| $a$ | Parallel pairs | Minimum nonzero weight |
|---|---:|---:|
| $1+2u$ | 0 | 4 |
| $2+u$ | 576 | 2 |

## Why both generators qualify

Both values of $a$ have order 24. For $n=24$, a root of $Z^{24}-a$ has order 576. Its order divides 576 and its 24th power has order 24, forcing the full powers of both 2 and 3 in 576. The first positive $j$ for which $25^j=1\pmod{576}$ is 24. Thus the Frobenius orbit has length 24 and the polynomial is irreducible.

To double the degree, observe that the norm of a root of the irreducible $Z^n-a$ is $-a$. This is a nonsquare because $a$ is primitive and $-1$ is a square in $F$. The root is therefore a nonsquare too. Adjoining its square root doubles the degree, proving irreducibility of $Z^{2n}-a$. This establishes $K=F(z)$ throughout. The theorem requires a field generator, with no requirement to generate the multiplicative group.

## Counting the parallel pairs

In the [projective-line code](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Definitions.lean#L135-L143), an ordinary edge $x\in K^*$ joins $x+F$ to $z/x+F$. The [twist](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line/Graphs.lean#L46-L48) permutes the labels on a line. Two ordinary edges $x,x+t$ are parallel exactly when $t\in F^*$ and $z/x-z/(x+t)\in F^*$. On putting $v=x/t$, this says

$$
v(v+1)=\lambda z\qquad\text{for some }\lambda\in F^*.
$$

For each $\lambda$, the discriminant $1+4\lambda z$ is nonzero. Its norm to $F$ is $1-(-4\lambda)^n a=1-a$, by the minimal polynomial. In finite fields of odd order the square test on a nonzero element agrees with the square test on its norm, since raising the norm to the 12th power raises the element to $(25^n-1)/2$. The two values of $(1-a)^{12}$ are $-1$ and $1$, respectively.

The first choice therefore gives no pairs. The second gives two roots for each of the 24 choices of $\lambda$ and each of the 24 choices of $t$. Every ordered pair recovers both parameters. Dividing by two gives 576 unordered pairs. No edge has two different partners. Otherwise subtracting the two equations $x(x+t)\in F^*z$ gives $x\in F^*z$, and substitution forces $z\in F$.

## Why the distance changes

At $k=24$, the local Reed–Solomon condition on 25 symbols is precisely that they sum to zero. All monomials of degrees 0 through 23 sum to zero over $F$, and these evaluations span a space of dimension 24. This condition is invariant under the twist. As in the paper, keep only the usual coset vertices. The edges $0$ and $\infty$ each have just one such endpoint, on opposite sides. Lean’s [two additional fixed-point lines](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line/Graphs.lean#L94-L121) impose no constraint because constant evaluations are allowed.

There are $2|K|/25$ sum checks and they are independent. In any linear dependence, the check containing $0$ has coefficient zero because it alone uses that edge. This forces the check at every adjacent vertex to have coefficient zero too. [Connectedness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line/Graphs.lean#L56-L78) and [transitivity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line/Graphs.lean#L84-L92) reach every check. The fixed-point steps only repeat the same edge. This proves the dimension in the table.

Every vertex touched by a nonzero word must see at least two supported edges. A parallel pair with opposite labels meets the checks and attains weight two. With no parallel pair, suppose at most three edges are used. There can be at most one touched vertex per side and at most one ordinary edge between them. The only possible nonempty pattern then uses one ordinary edge and both half-edges. That ordinary edge would have $x,z/x\in F^*$, impossible.

Weight four is attained. The element $1+4z^2$ is a nonzero square in $K$, since $F(z^2)$ has index two in $K$ and all nonzero elements of that subfield are squares in $K$. Indeed $z^2$ satisfies a polynomial of degree $n/2$ and adjoining $z$ costs at most two. Take a root of

$$
x^2+(2z+1)x+z=0.
$$

The four edges $x,x+1,-x,-x-1$ are distinct and nonzero, since the equation rules out $x\in F$. Assign them $1,-1,1,-1$ respectively and zero elsewhere. The two consecutive pairs share their first endpoints. Since $z/x+z/(x+1)=-1$, the first and fourth, and the second and third, share their second endpoints. Every sum vanishes.

## What survives

The [proof of Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line.lean#L23-L48) requires no assumption about parallel edges. At $k=24$ the distance bound is $-9/625$, so the different exact distances are compatible with it. The graph distinction also holds at $k=11$, where the guaranteed rate and distance are both positive, $1/625$ and $56/625$. The minimum weights in the table concern only $k=24$. The [separate graph on the special linear group](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Line.lean#L50-L57) still has no parallel edges for either choice.

[Findings 10 and 96](../../v1-audit/203/README.md) concern separate boundaries. The [additive action](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/SquareZero.lean#L30-L53) gives [consistent incidences](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Hypergraph.lean#L43-L82) even when distinct edges have identical endpoints. The [distance proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Distance.lean#L84-L107) uses expansion by volume on the connected action. The [large-girth construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L127-L146) uses another graph entirely.

## Reproduction and scope

Run `sh replay.sh` here with Lean 4.34.1, Std and Python 3.10 or later. [Incidence.lean](Incidence.lean) checks the base-field calculations, the first Frobenius return, the degree multiples, the pair count, the two support lower bounds under the stated counting hypotheses, and the numerical guarantees. The [runner](replay.sh) compares [nine axiom reports](expected.log) and [two finite checks](field.log).

[field.py](field.py) computes in the two degree-24 quotients, checks the orbit lengths, tests all 24 discriminants in each extension, reconstructs every parallel pair and verifies the four-edge patterns. It does not enumerate the whole field. The general field arguments, the identification of the code and the passage from incidences to the counting hypotheses are written proofs. This replay does not recompile Tanner.
