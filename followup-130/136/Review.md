# Note 136 · A growing field size and a pointwise minimum

**Secondary review of the size convention in Proposition 8.1.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000136-nike-party-separation/tex/tight.tex#L6-L6) and [formal parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000136-nike-party-separation/lean/NikeParties/Statements.lean#L72-L74) require a power of two of at least two and polynomial size. A separate condition requires $q(n)\ge k+d$ for every $n$ when $d\ne1$.

The [example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000136-nike-party-separation/lean/NikeParties/Sanity.lean#L72-L76) establishes polynomial time for $q(n)=2^{\lfloor\log_2 n\rfloor+1}$, with Lean’s convention that the integer logarithm of zero is zero. For positive $n$, $n<q(n)\le2n$. Even at powers of two the strict lower inequality holds because the exponent increases by one. The value at zero is two.

The example demonstrates growth alone. For $k=d=2$ its value at $n=1$ is two, below the separate minimum of four. For fixed $k,d$ the shifted example $q(n+k+d)$ meets that minimum at every index, with unary length bounded by $2(n+k+d)$. The general statement retains the pointwise requirement explicitly.

Run `python3 check.py` here for the [integer tests](check.py) and [log](check.log). This review covers numerical parameters only. No Lean rebuild or assessment of the main theorem was performed.
