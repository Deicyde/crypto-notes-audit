# Note 171 · When overlap one still leaves something to refute

**Theorem 1.2 has nonvacuous applications at its smallest printed positive overlap and degree exponents, $q=c=1$.** Keep the same $m=n^2$ ordered draws as in the [earlier check][old]. Decreasing the width by $2\log_2\log_2 n+O(1)$ changes the typical outcome after conditioning on the two hypotheses. This is a new application. I found no defect in either [main theorem][paper].

Put $L=\log_2 n$, $H=2^k$ and let $E$ denote [overlap at most $q$ and degree at most $HL^c$][defs]. All probabilities in the table are conditional on $E$ and tend to one as $n$ grows.

| Width | $q$ | $c$ | Typical result | Argument |
|---|---:|---:|---|---|
| $\lfloor L\rfloor$ | 1 | 1 | Satisfiable | [Prior second moment][old] |
| $\lfloor L\rfloor$ | 2 | 1 | Unsatisfiable | [Prior packing estimate][old] |
| $\lfloor L\rfloor$ | Any fixed natural number | 0 | Satisfiable | Degree bound below |
| Largest $k$ with $8k^2 2^k\le n$ | 1 | 1 | Unsatisfiable | Affine blocks below |

These are conditional statements. Satisfiability with high probability does not exclude exceptional unsatisfiable formulas. The table does not locate a sharp width threshold.

## What is being counted

The [sample][sample] consists of $m$ independent ordered clauses with distinct variables within each clause. There are $T=H(n)_k\le (2n)^k$ possible signed lists per slot. The [reduction][tosparse] uses the finite set of distinct lists. An exact repeat is ignored for degree. Reordering a list can change equality.

Fix the sequence of variable supports and let $R$ count the different supports. Eventually $k>q$, so the overlap test forces every occurrence of one support to use the same order and signs. Different supports must intersect in at most $q$ variables. Thus after fixing a feasible support sequence, degree counts only the supports containing each variable. Each support can independently choose any of $k!H$ tags, one order and one sign pattern. All combinations give equally likely samples. [Slots.lean](Slots.lean) proves the two inverse laws for this tag correspondence and identifies the distinct clauses in the degree filter. The finite counting interpretation uses the uniform sample above.

I rechecked the two earlier rows and reproduced [the finite log][oldlog]. At $q=1$ the degree used in Hölder counts distinct supports through a variable, bounded by $(n-1)/(k-1)$ by pair packing. At $q=2$, conditioning a prefix only on overlap allows a pair of slots to be reinserted with success probability at least $(1-\delta)^2$ by two consecutive union bounds, where $\delta=m\binom k3^2/\binom n3=o(1)$. This bounds their joint density without asserting conditional independence. The degree test in the lower bound is imposed separately on a packing of **distinct** supports, where one more support has inclusion probability for any specified variable at most $k/(n(1-\delta))$ given every other slot. Averaging this bound over unrevealed slots justifies sequential binomial domination. Repeating a fixed ordered clause afterward leaves degree unchanged.

## Lowering the degree exponent at the original width

[Lean][sparse] also allows $c=0$. Given any feasible support sequence, take $D=H$ in the [prior second-moment argument][moment]. Its Hölder step needs only a bound on the number of factors containing each variable. With $Z$ the number of satisfying assignments, summing degrees gives $kR\le nH$, so

$$
\ln\frac{\mathbb E[Z^2]}{\mathbb E[Z]^2}
\le \frac{R(H-1)}{2H^3(1-1/H)^{H+1}}
\le \frac{4R}{H^2}\le \frac{8}{k}.
$$

Indeed $H$ is even and $(1-1/H)^{H/2}\ge 1/2$ by Bernoulli's inequality, and $n<2H$. [Border.lean](Border.lean) checks the integer bounds after clearing denominators. Since $\mathbb E[Z]>0$, the probability of $Z=0$ is at most $\exp(8/k)-1=o(1)$ by Chebyshev. The estimate is uniform over the support sequence. This explains why the degree exponent matters even at $q=2$.

## Decreasing width at $q=c=1$

Take $k$ maximal with $8k^2H\le n$. Then $n<16(k+1)^2H$, so $k=L-2\log_2 L+O(1)$. Set $N=nH$. We will bound

$$
\Pr[\mathrm{SAT}\mid E] \le 2^{-n^2/200} + \exp((\ln 2-7/10)n)
$$

for $k\ge1024$. The numerical cutoff concerns the probability estimate alone.

**A large compatible alphabet.** Let $p$ be the least power of two at least $D=kH$. In a field of size $p$, select $k$ distinct abscissae and $D$ distinct slopes. A block has $kp$ variables $(x,y)$, one for each chosen abscissa and field element. Use the graphs $y=sx+b$ with the chosen slopes and all intercepts as clause supports. Any two points in different columns determine at most one such graph, and each point lies on exactly one graph per slope. Supports are distinct because $k\ge2$. Use $B=\lfloor n/(kp)\rfloor$ disjoint blocks. The unused variables are allowed by the theorem's variable bound. Choose one fixed order and signing per graph. There are

$$
u=BDp=BkpH\ge 3N/4
$$

labels since the discarded remainder is smaller than $kp\le 2k^2H\le n/4$. Every length-$m$ sequence over these labels passes $E$, including those missing some labels. Its degree is at most $D\le HL$. This gives **at least $u^m$ accepted samples**. These labels are used only to count samples in the denominator.

**Few distinct clauses are unlikely.** Put $v=\lfloor 7N/10\rfloor$. At most $T^v v^m$ samples use at most $v$ distinct ordered clauses. List up to $v$ labels with arbitrary padding and point each slot at one list entry. On $E$, the distinct list count equals $R$. The bound $2n\le 2^{k+\lfloor k/35\rfloor}$ follows from maximality, since $32(k+1)^2\le 2^{\lfloor k/35\rfloor}$ for $k\ge1024$. Hence $v\log_2 T\le 9m/100$ and $15v\le 14u$. It follows that

$$
\Pr[R\le v\mid E]^{200}\le
\left(\frac{T^v v^m}{u^m}\right)^{200}
\le \left(2^{18}(14/15)^{200}\right)^m\le 2^{-m}.
$$

When $R>v$, conditional on the supports, a fixed assignment satisfies all the signed clauses with probability $(1-1/H)^R\le e^{-7n/10}$. A union bound gives the second term in the displayed SAT estimate. This argument counts all accepted samples and does not assume that they resemble the affine blocks.

## Consequence and verification boundary

For any fixed complete Frege system with false in the basis, [the source gives a depth $d$][complete] at which every unsatisfiable draw has a refutation. Apply [Theorem 1.2][sparse] at that depth with $\epsilon=1/2$, $q=c=1$ and any fixed polynomial exponent $a$. For all sufficiently large $n$, with high conditional probability such refutations exist and every one at that depth has more than $n^a$ distinct subformulas and size greater than $n^a$. The depth is chosen before sampling. This does not assert existence at every smaller depth.

The new width also lies in [Theorem 1.1's range][random], since $N\le n^2\le NL^3$ eventually. Its unconditioned conclusion is separate. The [actual reduction][main] chooses an overlap constant from a high-probability estimate and increases the clause-count exponent by three for degree. It has no need to take $q=c=1$.

Run **sh replay.sh** here with elan and Lean 4.34.1. The four standalone Std files have 16 axiom reports, compared with [expected.log](expected.log) and reproduced in [verified.log](verified.log). [Grid.lean](Grid.lean) proves the incidence and overlap facts from the stated affine identities. Instantiate them with $sx+b$, $y-sx$, subtraction and $s(x-z)$, using cancellation for $x\ne z$. [Bounds.lean](Bounds.lean) checks the pack size, alphabet and exact integer tail comparison. Existence of the finite field, cardinality counts, probability arguments and transfer to the original theorems are written reasoning. The upstream proofs were not rebuilt.

[old]: https://github.com/Deicyde/crypto-notes-audit/blob/d846cc08e637a3dfa3b4d63885747f1a4b2b52d3/v1-audit/171/Overlap.md
[moment]: https://github.com/Deicyde/crypto-notes-audit/blob/d846cc08e637a3dfa3b4d63885747f1a4b2b52d3/v1-audit/171/Overlap.md#L16-L36
[oldlog]: https://github.com/Deicyde/crypto-notes-audit/blob/d846cc08e637a3dfa3b4d63885747f1a4b2b52d3/v1-audit/171/overlap.log
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/intro.tex#L13-L28
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Definitions.lean#L20-L31
[tosparse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Main.lean#L14-L29
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/RandomCNF.lean#L12-L24
[sparse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L28-L34
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Tests.lean#L22-L37
[random]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L13-L26
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Main.lean#L78-L95
