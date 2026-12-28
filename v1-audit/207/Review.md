# Note 207 · Does the correction work when gates share their inputs?

**Yes. The same polynomial bound gives a stronger version of Corollary 4.1.** For a circuit with at most $s$ gates at depth at most $h$, put $R=\lceil\log_2(32s)\rceil$, where $s,h\ge1$. With $x$ uniform on $n$ bits and $\omega=\exp(2\pi i/3)$, we get

$$
\left|\mathbb E_x(-1)^{C(x)}\omega^{|x|}\right|
\le 4\exp\left(-\frac{n}{16R^{2h-2}}\right).
$$

The [paper][paper] and [formal statement][claim] give 400 in place of 16. For example, at $n=s=10^6$ and $h=2$ the bounds are $4e^{-100}$ and $4e^{-4}$ respectively. This checks the circuit implication of Theorem 1.1. It uses only the theorem's [upper bound at a general degree][upper], independently of how the symmetric witnesses in [finding 68](../../findings-66-68/Residues.md) are chosen.

## The precise risk

An error probability of $1/16$ would swamp the desired correlation if we simply added it to the polynomial bound. The [paper][paper] uses an infinite series and [Lean][sourcevote] counts voting outcomes. A second issue comes earlier. A gate can have arbitrarily many wires from the same source. Controlling the probability of a mistake on each wire separately and adding over wires would lose the bound in terms of gate count.

The [shared approximation theorem][joint] bounds the chance of getting the **whole vector** of arguments wrong at a fixed input, meaning that at least one entry is wrong. It samples once per gate. In the [construction][sample], if each sampled gate works on its true input tuple, induction over the circuit gives the correct tuple at every output. No independence among wires is used. We checked this stronger premise where the [source removes the last gate][raz].

## Leave the output gate exact

Let $z=z(x)$ be the arguments at that gate before any local negations. Their joint circuit uses at most $s$ gates in depth $h-1$. Discard gates outside the dependency graph of the last gate. Direct input and constant wires remain available. Use $R$ tests per gate in the joint approximation. For each $x$ the probability of an incorrect vector is at most $s/2^R\le1/32$. Every coordinate in every sampled vector has degree at most $d=R^{h-1}$ over $\mathbb F_2$.

Therefore every fixed affine parity of $z$ has a random polynomial of degree at most $d$ with error at most $1/32$ on each input. Apply that parity to the **same** sampled vector. This works for repeated arguments and includes the constant tests.

The [allowed gates][gates] are affine parities or ANDs with free negations, including OR by De Morgan's law. Up to a global sign the sign of a signed AND is $1-2\mathbf1_{z=a}$ for a fixed pattern $a$. For $k$ arguments,

$$
\mathbf1_{z=a}=2^{-k}\sum_{b\in\{0,1\}^k}(-1)^{b\cdot(z+a)}.
$$

Each unmatched coordinate cancels the sum by pairing masks. Thus a bound $L$ for every affine parity correlation gives $\gamma+2L$ for the output, where $\gamma=\exp(-n/(8d^2))$ bounds the correlation of every degree-$d$ sign, including the constant one. This step costs no extra factor in degree regardless of fan-in. An output that is just an input or a constant already has degree at most one.

## A finite vote with a smaller loss

Fix an affine parity and draw $2m$ independent approximations to it. Take a majority with ties broken by a fixed bit. Each wrong voting pattern requires at least $m$ wrong draws, so at each input the chance of a wrong answer is bounded by $2^{2m}32^{-m}=8^{-m}$. The expected sign differs from the true sign by at most twice that. Independence is needed **between draws**. It is available by sampling the whole lower circuit again.

For each fixed list of draws expand the voting sign $v$ in the parity characters of the $2m$ answers. Each character after substitution is a product of signs of degree-$d$ polynomials. The sign exponents add in $\mathbb F_2$, so the product still has degree at most $d$ in its exponent. Orthogonality gives $\sum_b\widehat v(b)^2=1$ since $v^2=1$. Cauchy–Schwarz on the $2^{2m}$ coefficients gives $\sum_b|\widehat v(b)|\le 2^m$. Consequently the correlation of the vote is at most $2^m\gamma$, including after averaging over the draws. We may take

$$
L=2^m\gamma+2\cdot8^{-m}.
$$

Write $t=\exp(-n/(32d^2))$ so $\gamma=t^4$. Choose $m$ with $1\le y=2^m t\le2$. Then $L=t^3(y+2/y^3)\le3t^3$ since $(3-y)y^3-2=(y-1)((2-y)y^2+2y+2)\ge0$. The output correlation $F$ is at most $t^4+6t^3\le7t^3$. Also $F\le1$, hence $F^3\le F^2\le49t^6\le(4t^2)^3$. This proves the displayed bound, including $n=0$. At polynomial size and fixed positive depth the exponent has order at least $n/(\log n)^{2h-2}$, sufficient for the [language claim][class] after absorbing constants into one extra logarithm.

## Check at the smallest allowed depth

At $h=1$ the exact maximum is $(\sqrt3/2)^n$. A parity on $j$ distinct inputs has correlation $(\sqrt3)^j/2^n$ by factoring the expectation. Taking all inputs achieves the maximum. A consistent AND after repeated literals and constants are removed fixes a pattern on some subset. The contribution of that pattern to the unsigned wave has magnitude $2^{-n}$ because $|1+\omega|=1$. The full unsigned mean has the same magnitude. Thus the signed correlation is at most $3\cdot2^{-n}\le(\sqrt3/2)^n$ for $n\ge2$. Contradictory literals give a constant and the cases $n=0,1$ have only constants and parities up to sign.

[Votes.lean](Votes.lean) checks the approximation budget, the transform energy given orthogonality, the absolute coefficient bound, the voting error given the pattern probabilities, the balancing step and the final constant. The circuit reduction, orthogonality, sampling interpretation and exact depth-one calculation are written proofs. The replay uses cached Mathlib dependencies and does not rebuild Note 207.

[Integer checks](patterns.py) cover 511 signed input patterns, votes through 16 draws, 180,968 input and wire-list pairs with a shared lower gate, and 3,535 subset and pattern tests through seven variables. Run from this directory with the pinned Mathlib dependencies on LEAN_PATH and compare the [Lean](Votes.log) and [integer](patterns.log) transcripts.

    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true Votes.lean
    python3 -I -B patterns.py

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/tex/circuits.tex#L5-L15
[claim]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Statements.lean#L134-L143
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Frequencies/Three.lean#L98-L109
[sourcevote]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Circuits.lean#L107-L144
[joint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Smolensky.lean#L113-L118
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Smolensky.lean#L46-L69
[raz]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000207-mod-three-correlation-bound/lean/ModThree/Circuits.lean#L23-L52
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L95-L123
[class]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/CircuitClasses.lean#L37-L40
