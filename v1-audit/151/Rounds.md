# Note 151 · Does the extra round weaken the NOT-gate bound?

**The extra round loses a real finite guarantee.** At infinitely many input lengths, combining [Lean’s division into blocks][few] with [its extra round for the output][extra] allows a numerical NOT-gate count that the [printed Lemma 17.5][count] excludes. This is a limitation of that deduction. The authors [explicitly omit][omit] the finite lemmas. Below we recover them from the earlier formal subcube result. The [proof of Theorem 17.3][asymptotic] absorbs the lost round since the number of rounds tends to infinity. The [main monotone majority bound][monotone] only needs one threshold application.

## Where the estimates separate

Use binary logarithms. Write $P(x)=2x^2\eta_P(x)$ for the [paper recurrence][seq] and $F(x)=2x\eta_L(x)$ for [Lean's][next]. In the [printed parameters][par], [Lean uses][eta] $D^q$ in place of $D^{q+1}$. Thus

$$
F(x)>2^{2^x},\qquad P(x)\le2^{B(x)},\qquad B(x)=2^{x+9}x^2.
$$

Put $c_0=400$, $c_{j+1}=P(c_j)$. For any $t\ge2$, take $x=c_{t-1}$, $N=8tB(x)$ and $n=2^N$. The [three circuit classes][goal] are nonempty at these lengths. The [formal construction][build] gives majority and parity in at most $176n$ gates. An inverter uses $n$ gates by direct negation.

Lemma 17.5 requires more than $t(N-2B(x)-1)$ NOT gates in all three cases. Test the smaller number $v=(t-1)N+1$. For every block count $r$ and width $l$ with $v\le rl$, the formal numerical conclusion for this choice is

$$
n<F^{r+1}(3e)\,2^l
$$

where $e\ge1$ is the linear size multiplier and superscripts denote iteration. For $r<t$, already $l>N$. For $r\ge t$, even $F^{t+1}(3)>n$.

Indeed $F^t(3)>8xB(x)$ by induction. At $t=1$ the left side has 20,892 bits against 438. For $y=P(x)$ we have
$\log(8yB(y))\le 2^{B(x)}+12+3B(x)<2^{8xB(x)}$.
Apply the lower bound on $F$ and use $x\ge t$. Thus every choice of rounds passes this numerical test at $v$. The resulting integer shortfall from the majority requirement exceeds $6tB(x)-t-1$. This comparison concerns the inequalities alone.

## Recovering the finite claims

Now allow any $c_0\ge1$. Use [the formal subcube lemma][cube] directly with [the paper's starting conditions][start], taking $n/(c_0+1)\le k\le 2n/3$. After $j$ rounds retain height
$a_j=\lfloor k/\prod_{i<j}\eta_L(c_i)\rfloor$
on each side of layer $k$. Successive floors give exactly this height. For $1\le j\le t$ the recurrence gives $c_j\ge2c_0^2\prod_{i<j}\eta_L(c_i)$. Since $k\ge c_t\mu$, we have $a_j\ge\mu$ and $c_j a_j\ge c_0^2 k\ge c_0(n-k)$. Thus even the **whole** circuit fits each round's size budget. Use $a_j$ for the new height and stage bound. A chain bound gives [a single stage function][stage] by taking the maximum number of NOT-vector changes on a chain ending at each point.

Under the respective size and length assumptions of Lemma 17.5 use $k=\lceil n/2\rceil$ for majority and $\lceil n/(c_0+1)\rceil$ otherwise. Set $\lambda=\lfloor\log(k/c_t)\rfloor$, skipping the trivial negative case. Freeze up to $\lambda$ new NOT gates per round in topological order, using the longest prefix with at most $j\lambda$ such gates in round $j$. [The counter][counter] needs at most $\mu=2^\lambda$ stages. If all NOT gates fit, include the majority output in the final round since $\lambda+1\le\mu$. Its endpoints disagree. For parity or inversion, the remaining circuit has output drops on at least $\mu$ steps of a maximal chain. [Markov's bound][markov] requires more than $\lambda$ further NOT gates. Since $\lambda>\log n-2\log c_t-1$, both inequalities follow.

For [Lemma 17.6][depth] take its $r=\lceil\tau/(2t)\rceil$. At the end of each depth band of width $2r$, [unfold][unfold] the NOT gates reached so far and one selected output if reached, stopping at the middle of the band. At most $(\nu+1)2^r$ middle nodes determine those targets. From the middle, unfold just the NOT gates back to the start. Each determining node can rise at most once and cannot fall since earlier negations are frozen. Freezing the middle nodes makes the final output constant, or makes every output monotone for inversion. Either contradicts the required function, giving $k<c_t(\nu+1)2^r$ as needed.

[Integer tests](rounds.py) check the induction bounds, nested floors and size budgets. Run **python3 -B rounds.py** and compare with [the log](rounds.log). The general arguments are by hand. No large circuit was built.

[few]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/Rounds.lean#L71-L75
[extra]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/Rounds.lean#L131-L140
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/negations.tex#L58-L73
[omit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/FewNegations.lean#L7-L14
[goal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Statements/Circuits.lean#L32-L43
[seq]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/negations.tex#L41-L45
[next]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/Rounds.lean#L13-L18
[par]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/subcube.tex#L11-L19
[eta]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/QuietInput.lean#L17-L22
[build]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/Counting.lean#L104-L117
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/NotGates.lean#L92-L97
[start]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/negations.tex#L47-L55
[stage]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/NotGates.lean#L46-L50
[counter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/NotGates.lean#L74-L81
[markov]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/circuits.tex#L58-L65
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/negations.tex#L79-L89
[asymptotic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/FewNegations.lean#L38-L80
[monotone]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits.lean#L92-L111
[unfold]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Circuits/Depth.lean#L18-L37
