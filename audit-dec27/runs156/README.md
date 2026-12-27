# Note 156 · Can the hard lengths be isolated?

**Theorem 1.1 survives a stronger test.** Its conclusion asks for infinitely many hard input lengths for each fixed circuit exponent. The proof actually gives entire intervals of hard lengths, shared by any finite collection of the witnesses. This uses the order of choices in an intermediate lemma. We checked that a weaker, pointwise reading would lose this consequence.

For example, one can choose a language for the linear gate budget, one for the quadratic budget and one for the cubic budget. For arbitrarily large $u$, all three resist their respective budgets at **every integer length from $u$ through $u^{100}$**. The same three languages work for any other fixed power in place of 100.

## The guarantees compared

* [Theorem 1.1][intro] and [the formal lower bound][formal] allow the language to depend on the exponent. The negation of [eventual circuit size][size] means failure at arbitrarily large lengths. [Proposition 10.2][time] and its [Lean formulation][stmt] put a single constant in the verifier time bound before the integer exponent.
* [Theorem 1.2][main] takes a common real exponent $k>1$ for all NP languages. Lean includes $k=1$ as well. The conclusion includes circuits of size $m^{2k+ε}$ for every linear-space language and every $ε>0$. The [proof][proof] keeps $k$ fixed and uses only one NP language per linear-space language and $k$. This does not assume that the circuit descriptions can be computed.
* [Corollary 10.1][cor] allows the NP language to depend on $ε$. [Lean][stmt] chooses it before $ε$ and adds a length-by-length implication for each fixed $η$ with $0<ηk<ε$. The paper's proof uses the ceiling of $m^{2+η}$ and Lean uses the [floor][pow]. The longer argument below covers both at once. The construction differs from the [oracle cost question in finding 86](../../note-156/README.md).

## An implication that really needs the earlier lemma

Fix a linear-space language $H$. Suppose that for every fixed real $b>2$, all sufficiently large $m$ have this property. A cheap circuit at length $\lfloor m^b\rfloor$ for an auxiliary language supplies suitable circuits for the computation at $m$. The cutoff may depend on $b$. Does having a cheap circuit somewhere in every interval $[x,x^2]$ suffice by this statement alone?

**No.** As a test of the length quantifiers, put $m_0=2$ and $m_{j+1}=m_j^2$. Declare the computation difficult exactly at $m_j$ and the auxiliary circuits cheap exactly at $2m_j$. The cheap lengths start at 4, and each next one is half the square of the previous one. Thus every interval $[x,x^2]$ with integer $x≥2$ contains a cheap length.

For a fixed $b>2$, take $t$ with $2^t≤b<2^{t+1}$. If $b=2^t$, then $m_j^b=m_{j+t}$ lies strictly between consecutive cheap lengths for large $j$. Otherwise $\lfloor m_j^b\rfloor$ eventually lies strictly between $2m_{j+t}$ and $m_{j+t+1}$. Indeed $m_j^{b-2^t}$ and the upper gap $m_j^{2^{t+1}}-m_j^b$ both tend to infinity. Thus the pointwise implication holds at every sufficiently large length for each fixed exponent, yet difficult lengths persist. The same example works with ceilings. These are abstract predicates on lengths. We make no assertion that actual Boolean circuit complexities realize this pattern.

## The stronger conclusion

There are a constant $c$ and languages $L_k$ in $\mathrm{MATIME}(n^{ck})$, one for each integer $k≥1$, such that for every pair of positive integers $r,d$ and every $N$,

$$
\exists u≥N\quad \forall k\in\{1,\ldots,r\}\quad
\forall n\in[u,u^d]\cap\mathbb N,\qquad
\operatorname{size}(L_k\text{ at length }n)>n^k.
$$

Here size counts binary gates. Either the chosen languages are each hard at every sufficiently large length, or they can all be chosen in $\mathrm{NTIME}(n^{c'k})$ as well, with a separate constant $c'$. The assertion leaves open whether a single language resists every polynomial budget, and it does not exclude arbitrarily large easy lengths in the second case.

### The two cases

The [paper’s proof][time] splits according to whether quantified Boolean formulas have polynomial-size circuits. The [formal proof][cases] instead takes one [diagonal language][diag] $H$ in polynomial space and splits on $H∈\mathrm{MA}$. Work throughout with the [empty oracles][world]. The [conversion lemmas][empty] identify the NP and MA classes and preserve the gate budget in both directions. The extra empty-oracle gates are constants.

Write $U_j$ for the language of strings $x$ for which the encoded pair $(x,|x|^j)$ belongs to $U$. The [padding][pad] uses unary numbers. The [circuit slice at length $n$][slice] therefore uses padding $s=n^j$.

1. If $H∈\mathrm{MA}$, let $L_k=H_k$. Each is hard at all sufficiently large lengths by the diagonal lemma itself. The maximum of the first $r$ cutoffs works for all of them. The [padding time lemma][ma] gives the common linear dependence on $k$.
2. Otherwise choose [a positive integer space exponent][space] $a$ for $H$. The [arithmetization][arith] fixes one polynomial family with dimension $M(m)≤K(m^a+1)$ and final stage $I(m)≤M(m)^2$. Write $D(m)$ for its degree bound. [Proposition 9.3 in Lean][lift] supplies **one** $U∈\mathrm{NP}$ and constant $C$ for this family before choosing any lengths or budgets. Put $L_k=U_{2k}$. Apply the [NP padding lemma][np] to $U$ and separately the [MA padding lemma][ma] using [NP inclusion][empty]. Both time exponents are linear in $k$. We do not infer one time bound by changing the clock of the other.

### A single cheap circuit would be enough

In the second case set $X=m+M(m)^2+I(m)+1$, $b=2a+3$ and $E=2bdr$. For any $1≤k≤r$ and $m^b≤n≤(m^b)^d$, set $t=n^k$, $s=n^{2k}=t^2$ and $q=1+\lfloor\log_2 s\rfloor$. For all sufficiently large $m$, uniformly over these choices,

$$
CXm^2≤m^b,\qquad s≤m^E,\qquad (C+1)q≤m.
$$

The first estimate uses $X=O(m^{2a})$. The last follows from the polynomial upper bound on $s$. Consequently $CXq^2≤n$, $n≤s$ and $Cqt≤s$. These are exactly the three numerical premises of [the local lemma][lift].

If $L_k$ has a circuit of size at most $t$ at this one length, the lemma gives a **single** field index $κ$ for all stages, with

$$
3I(m)D(m)≤2^{κ+1},\qquad 2^κ≤s^C≤m^{EC},
\qquad \text{each stage has size at most }Cqt≤m^E.
$$

The bound controls half the field cardinality itself. By [enlarging budgets][mono], the exponent $B=\max(EC,E)$ covers both bounds. It is independent of $m,k,n$ once $r,d$ have been fixed.

If there were a cheap choice of $k,n$ in this range for every sufficiently large $m$, we would have exactly [the polynomial circuit condition][family]. The index and circuits may change with $m$. [The verification protocol][protocol] then puts $H$ in MA, a contradiction. So at arbitrarily large $m$ **all** choices are hard. Take $u=m^b$. The argument never asks a verifier to search for an easy length or to compute the successful exponent.

## Consequence for Theorem 1.2

A related test weakens the hypothesis about NP. Fix $k≥1$. Suppose that each NP language has a circuit of size $n^k$ or less at some integer $n∈[x,x^d]$ for every sufficiently large integer $x$, with a finite $d≥1$ allowed to depend on the language. Then **PSPACE is contained in P/poly and equals MA**. For each polynomial-space computation take its $U$ as above and choose $U_{2\lceil k\rceil}$ before learning $d$. Round $d$ up, take $x=m^{2a+3}$ and use budget $n^{\lceil k\rceil}$. The preceding argument gives polynomial-size circuits for the stages at every sufficiently large $m$. Apply [the last-stage projection][projection] and the protocol, then [MA containment in PSPACE][proof].

For the precise linear-space exponent, the local lemma also handles a whole interval without rounding $k$ up in the gate count. Use $s=n^{2\lceil k\rceil}$ and $t=\lfloor n^k\rfloor$. For each $ε>0$ there are constants $A,B'>0$ such that a cheap circuit at **any** integer length

$$
A m^2(\log_2 m)^2≤ n ≤ B'\,m^{2+ε/k}/(\log_2 m)^{1/k}
$$

suffices for size $m^{2k+ε}$ at $m$, once $m$ is large. In this range $q≤J\log_2 m$ with $J$ fixed using the upper endpoint and $B'≤1$. Since $X≤K'm^2$, choose $A≥CK'J^2$ and $B'$ small enough that $CJ(B')^k≤1$. Then $CXq^2≤n$, $Cqt≤m^{2k+ε}$ and $Cqt≤s$ because $s/t≥n$ and $Cq≤n$ eventually. The final projection adds no gates. This interval contains both roundings used in Corollary 10.1, with one cutoff on any closed subinterval of $0<η<ε/k$. If the NP hypothesis gives hits for **every** real $d>1$, use $x$ equal to the rounded-up lower endpoint and choose $2d<2+ε/k$. This recovers the original exponent. No conclusion from merely infinitely many cheap lengths is used.

## Reproduction and scope

Run `sh replay.sh` here with Lean 4.34.1. The [runner](replay.sh) uses only Std, builds in an empty temporary directory and compares [24 axiom reports](expected.log). The checks use the following division of work.

* [Growth.lean](Growth.lean) proves the dimension and digit estimates, including an explicit threshold.
* [Intervals.lean](Intervals.lean) checks the three numerical hypotheses, the output bounds and the simultaneous quantifiers.
* [Bridge.lean](Bridge.lean) spells out the common field and all-stage condition. It derives the interval theorem and the implication from frequent cheap lengths given the local lemma, monotonicity, protocol, padding and diagonal interfaces.
* [Countermodel.lean](Countermodel.lean) checks the length example and the implication for any link satisfying the stated eventual bracket. The asymptotic comparison for fixed real powers is written above.

The correspondence to the pinned definitions, application of the upstream theorems, and the real-exponent interval in the last section are written arguments. These checks do not import the original project or reprove its circuit construction, diagonalization or verifier.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/intro.tex#L12-L16
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/intro.tex#L25-L31
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/bound.tex#L21-L31
[cor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/tex/bound.tex#L3-L12
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Statements.lean#L16-L33
[stmt]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Statements.lean#L35-L53
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/CircuitClasses.lean#L25-L29
[pow]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Definitions/Classes.lean#L17-L28
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Main.lean#L74-L111
[cases]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Main.lean#L113-L126
[diag]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Diagonalization.lean#L107-L123
[world]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/World.lean#L44-L52
[empty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/MerlinArthur.lean#L70-L101
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/Oracles.lean#L41-L45
[slice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Compression/Language.lean#L19-L24
[ma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/Padding.lean#L122-L143
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/OracleSpace.lean#L41-L48
[arith]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Arithmetization.lean#L55-L60
[lift]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Induction.lean#L15-L25
[np]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Background/Padding.lean#L98-L121
[mono]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Descriptions.lean#L29
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Family.lean#L63-L71
[protocol]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Protocol.lean#L145-L173
[projection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Exponent.lean#L22-L39
