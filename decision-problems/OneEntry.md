# Note 191 · A single entry controls mortality

**The two-by-two theorems survive the specification audit.** The construction implies a stronger result. There is one fixed finite set of positive-determinant integer matrices for which mortality is undecidable when the only additional matrix has the form

$$
R_m=\begin{pmatrix}0&0\\1&m\end{pmatrix}
$$

with $m$ a positive odd integer. Even the question whether the language of zero products is regular is undecidable here. For every input in the reduction that language is context-free.

These are deductions from the pinned construction. The upstream theorems do not claim these normal forms or the language result.

## What Lean actually asks

[Theorems 1.1 and 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/intro.tex#L9-L26) match the [formal quantifiers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Statements.lean#L13-L30). One set works for every rank-one input. A single, possibly different, rational alphabet works simultaneously for matrix membership, vector reachability and projective reachability. [Products are nonempty](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Definitions.lean#L6-L29) and allow repetitions. No inverses are supplied as operations. The [promise definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Partrec.lean#L16-L30) permits arbitrary behavior outside the promised set. Rank one for these integer matrices means [nonzero with determinant zero](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Denominators.lean#L33-L50).

There is a genuine distinction between an empty word and a possibly empty gap between consecutive singular factors. For example, $\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)^2=0$ even with no nonsingular letters. The [general gap lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Background/Semigroups.lean#L46-L50) allows the empty gap. In the actual reduction the [switch count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L200-L223) forces three switches in every successful gap. The example therefore creates no false positive.

The [counter-machine definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/CounterMachine.lean#L21-L49) starts with input $n$ in the first counter and the others zero. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo.lean#L54-L94) chooses a machine and its finite constants once. The input functions [are computable](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Reduction.lean#L74-L93), and [clearing denominators](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Denominators.lean#L15-L31) is effective. The numbers below can have exponentially many bits in the numerical value of $n$. Only computability is needed.

## Make three entries of the singular input constant

Use the [allowed numbering](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L18-L45) with initial vertex 0 and final vertex `Left` numbered 1. Every other vertex can be given a distinct number in the remaining range. Take the four primes as in [the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L99-L111). Write

$$
p=\prod_{j=1}^4p_j,\quad K=\kappa_0=8p^4,\quad J=\kappa_3=p^7,\quad
H=\prod_{j=1}^4p_j^{8(7-j)},\quad N=2^n,\quad y=H^N.
$$

The [first and last moves](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Graph.lean#L120-L127) have multipliers $\mu(0,N)$ and $1/y$. Substituting them into the [definitions of $u,v,T$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L183-L205) gives

$$
v=\binom{17K}{1},\quad u^\top=(1/y,-J)U_{-1},\quad
T=U_1\begin{pmatrix}Jy/K&-16Jy\\0&1\end{pmatrix}.
$$

In particular $v$ is **independent of the input**. Put

$$
\binom ac=U_{-1}v=\binom{289K-16}{272K-15},\qquad
m=Jcy-a,\qquad B=[-U_1e_1,\ v].
$$

Here $e_1=(1,0)^\top$. We have $0<a<2c$, $Jy>2$ and $\det B=-c$. Since $J,c,y$ are odd and $a$ is even, $m$ is positive and odd. Direct multiplication gives

$$
-y B^{-1}(vu^\top)B=R_m,\qquad R_m^2=mR_m\ne0 .
$$

Conjugate every fixed generator by $B$ in the same direction, clear denominators and divide out any common integer factor. Nonzero scalar multiples preserve zero products and projective actions, and determinants stay positive. Thus [Proposition 5.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Reduction.lean#L47-L72) proves the claim. The singular input itself is primitive, nonnegative and has rank one. The sequence of allowed $m$ is increasing, computable and unbounded, so membership in this sparse promise is decidable by generating terms until one reaches or exceeds the candidate.

## No successful trajectory needs a pole

The same fixed integer alphabet gives undecidable reachability from $0$ to $-m$ using linear fractional maps on ordinary rationals, with a move forbidden whenever its denominator vanishes. The image and kernel of $R_m$ are represented by $(0,1)$ and $(-m,1)$.

In general these conventions disagree. With the single determinant-one generator $x\mapsto (x-1)/x$, the projective path $0\to\infty\to1$ exists, while the rational action has no legal first move from zero. A successful word [must follow a path](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L211-L223). After an arbitrary prefix, include the first edge and call the resulting path $\pi$ with endpoint $t$. In the original basis the reached point is $U_t g_\pi(0)$. A pole in the new basis would put this at $B\infty=U_1\infty$, requiring $g_\pi(0)=U_{1-t}\infty$. For $t=1$ the right side is infinite. Otherwise it is a unit at **all four** primes since the two integers in $(1-16(1-t))/(-16(1-t))$ are nonzero and smaller in magnitude than any prime. Yet the prefix has at most three switches, so [some index is good](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Ties.lean#L193-L210) and [the finite value $g_\pi(0)$ is a nonunit there](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L75-L93). Both cases are impossible.

Over the rationals, before clearing generator denominators, the same conjugation also gives exact vector reachability from $(0,c)$ to $(-m,1)$, since $B^{-1}TB(0,c)^\top=(-m,1)^\top$. Exact equality implies the projective condition in reverse. These maps can have nonconstant denominators. The paper's [separate question on arbitrary affine maps](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/boundary.tex#L15-L19) remains open in this argument.

## One varying entry also suffices for exact matrix membership

For example, $\operatorname{diag}(1/2,1)$ sends $e_1$ to $e_1/2$ and belongs to its own semigroup. Every product of its cleared version $\operatorname{diag}(1,2)$ fixes $e_1$. Clearing every generator denominator indiscriminately would [lose the target scalar](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/boundary.tex#L7-L7). Instead put $A=272K-16$, $D=256K-15$ and $C=[-U_1e_1,(16K,1)^\top]$. Conjugate the original rational generators by $C$, then multiply **only** the switch from the halting vertex to `Down` by $8D$. The new target is

$$
T'=8D C^{-1}TC=
\begin{pmatrix}p^3D^2 y+128A &8A\\128&8\end{pmatrix}.
$$

It has strictly positive integer entries, determinant $8p^3D^2y$ and entry gcd one because the top left is odd. A genuine accepting path uses the scaled switch exactly once. Conversely, equality to $T'$ implies the original projective condition, which forces halting even before counting the scale. The same alphabet also witnesses undecidable exact vector and projective reachability by taking source $(-K,c)$ and target $T'(-K,c)^\top=8D(A-JDy,1)^\top$. Indeed $C(-K,c)^\top=Dv$. The fixed generators here are **rational**. This gives no undecidability claim for exact membership with integer generators.

## Exact alphabet size

Let $r$ count rules and $t_i$ count branch states testing counter $i$ in the paper's indexing. [Each branch gives two rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Machines.lean#L113-L122), so there are $r-t_1-t_2$ nonhalting states. The [two edge tables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L34-L67) give one descent loop per such state, three edges per rule, one extra exit per zero test of counter 2, and eight sweep or switch edges. The total is **exactly $4r+8-t_1$**, even after identifying scalar multiples.

For the last point, suppose two wrapped edges $U_t g U_{-s}$ and $U_{t'}g'U_{-s'}$ agree projectively. Apply them to $U_s\infty$ to get $U_{t-t'}\infty=g'U_{s-s'}\infty$. If $s\ne s'$, the input to $g'$ is a unit at every prime. A one-edge path has a good index, so the right side is a finite nonunit there. The left side is either infinite or a unit there. Thus $s=s'$, then $t=t'$. The two unwrapped affine maps coincide. Their slopes determine both step coordinates from the first two prime exponents, and the constant terms determine the marks. The [formal edge set](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Graph.lean#L101-L118) introduces no other distinctions.

An undecidable machine must test its input counter at least once in its program. Otherwise the control sequence is independent of the input. Thus $t_1\ge1$. Using only the [external machine count cited by the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/boundary.tex#L9-L9) of 377 rules in this model, at most 1,516 matrices including the singular one suffice. The upstream [formal bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L104-L111) of $4r+8$ fixed letters is valid. The cited source lets us do better.

[Quartz, Shevchenko, De Sterck and Liu, Proposition 4.1](https://arxiv.org/pdf/2611.06562#page=7) place the input in counter zero and start the other at zero. Their [Lemma B.1, Equation B.1](https://arxiv.org/pdf/2611.06562#page=16) gives 88 and 73 increment instructions, and 80 and 28 conditional decrements on the respective counters. Their counter zero corresponds to the first counter here. This yields $r=88+73+2(80+28)=377$ and $t_1=80$. The construction therefore uses $4(377)+8-80=1436$ nonsingular letters, **1,437 matrices in total** with the singular input. This is a count for the indicated construction. It uses the cited universality theorem and reported instruction counts. I did not rebuild the simulator or minimize across other constructions.

## What all successful words look like

Read letters in action order, so later matrices multiply on the left. Write $\mathcal A$ for the fixed nonsingular alphabet. For a halting input the successful gaps over $\mathcal A$ form exactly

$$
\{\,u_0\,L^j\,s\,F^j\,u_1:j\ge0\,\},
$$

where $L$ is the unmarked rightward loop, $s$ the final switch and $F$ the leftward loop. Here $u_0,u_1$ are fixed words for that input.

Indeed [balance forces the computation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L85-L91). Determinism selects the rule, and the return distance fixes the loop count and exit, including the two different residues for the second zero test. All nonzero marks of the computation lie at distinct points of the positive half-axes. The vertical sweep is forced down to the origin, erasing precisely the vertical marks, with the final odd mark accounting for the extra unit at the start. The horizontal sweep must reach the furthest horizontal mark $X\ge7N$, with its erasures also forced. Let $u_0$ end there. The sweep may continue $j$ extra unmarked steps. Returning to $7N$ then takes $j+X-7N$ leftward steps, so $u_1=F^{X-7N}$. Every such choice balances. Conversely there are no other choices, and distinct edges give distinct letters. In the original rational basis, all these words [multiply to the same $T$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L200-L203).

Let $\Sigma=\mathcal A\cup\{R_m\}$. By [factoring between successive singular letters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L213-L217), the zero language is empty for nonhalting inputs. For a halting input it is precisely

$$
\Sigma^*R_m\,u_0\,\{L^j s F^j:j\ge0\}\,u_1R_m\Sigma^*.
$$

This language is deterministic context-free. For this fixed halting input, a pushdown automaton scans the gaps between consecutive singular letters. In a gap it consumes the fixed prefix, pushes one symbol per $L$ up to $s$, pops once per $F$ while the stack has such symbols, then checks the fixed residual suffix $u_1$. A mismatch discards the rest of that gap. Each new singular letter closes the old gap and starts a new one unless the previous gap succeeded, in which case acceptance is permanent. The nonhalting case is the empty language. This is a separate existence statement for each input in the reduction. No algorithm constructing these automata from the input matrices is assumed.

If it were regular, intersecting with $R_m\mathcal A^*R_m$ and removing the fixed prefix and suffix by quotients would make $\{L^j s F^j:j\ge0\}$ regular. Its prefixes $L^j$ are distinguished by the suffixes $sF^j$, a contradiction. This proves the regularity claim with matrices as input. Reversing the multiplication convention reverses the languages and preserves both properties.

## Reproduction and limits

Run `python3 one_entry.py` with Python 3.9+ and compare [the log](one_entry.log). [The independent script](one_entry.py) checks all 588 one- and two-nonhalting-state instruction tables with start state fixed to zero, using prime bounds that include Lean's isolated vertices. It verifies the transformed matrices, targets, prefix denominators and negative controls for the [one-rule example](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L93-L95) on inputs 0 through 3. It tests 49 terminal count pairs and rejects all 1,885 words of length at most three for input zero. These checks cover finite instances. The deductions above use the pinned source proofs, without a full Lean rebuild or a formalization of the extensions.
