# Note 151 · Can the restriction rate be chosen from the formula size alone?

**No.** Even knowing the number of inputs and the exact minimum number of ordinary leaves, one needs at least a constant times $1/\varepsilon$ candidate rates to guarantee one works for each function of that dimension and minimum size. Yet a single finite list of rates works for every input length, with most of the list good for each individual function. These are consequences of the constructions behind [Theorem 3.1][paper] and [Remark 14.2][remark]. They confirm the scope of the proof of Theorem 1.2. I found no new defect in the majority bounds.

## What the theorem needs

Write $L(f)$ for the fewest literal occurrences in a De Morgan formula. Write $E_f(p)$ for the mean minimum number of parity leaves **after** a random restriction. The [two minima][sizes] allow constants of cost zero. Fixing inputs or ignoring unused inputs cannot raise either minimum. In a parity leaf, fixing coordinates just removes those coordinates and may complement the leaf.

The [formal statement][formal] agrees with the paper. For every sufficiently small $\varepsilon>0$, set $M=2^{\varepsilon^{-400000}}$. For every $n$ and Boolean $f$ on $n$ variables, some $p\in[1/M,1]$ satisfies

$$
E_f(p)\le \varepsilon p^2 L(f)+M.
$$

The [resistance statement][resists] chooses an interval **before** producing a dimension and a function. Taking the whole interval recovers the [necessary lower bound on $\log M$][range]. This alone does not count how many widely separated choices are needed when the dimension and size are fixed first. The following comparison does.

## A list chosen after seeing the size can still fail

Fix $T\ge1$ an integer and $M\ge1$. For every sufficiently large integer $s$ and every $n\ge2s$, specify **any** $T$ numbers $a_j\in[1/M,1]$. There exists a Boolean $f$ on $n$ inputs with **exactly** $L(f)=s$ such that

$$
E_f(p)>\frac{p^2s}{2\cdot10^{10}T}
\quad\text{for every }p\in\bigcup_j [a_j,2a_j]\cap [1/M,1].
$$

Take $s\ge4\cdot10^{10}TM^3$ as well. Then $M\le p^2s/(4\cdot10^{10}T)$. If $\varepsilon\le1/(4\cdot10^{10}T)$, every offered rate fails, even if each can be doubled or increased by any smaller factor up to the cap of one. The threshold on $s$ is independent of the list. One can take $s=\lfloor n/2\rfloor$ for every sufficiently large $n$.

**Build the function.** Let $N=\lfloor\sqrt{s/(36T)}\rfloor$, large enough that $N/M\ge\max(600,4T)$. Use the [switched inner products][core] in the Lean proof. Term $j$ has one switch, the parity of $N$ fresh bits. With the switch on, it computes the inner product modulo two of two lists of $m_j=\lfloor N/b_j\rfloor$ parities, each on a fresh block of $b_j=\lceil 4/a_j\rceil$ bits. The function $h$ is the OR of the terms. Allocate all $N$ potential pairs per term, even those unused, as in [the source][blocks]. This takes at most $TN(1+10M)\le s$ inputs. The [size bound][core-size] gives $L(h)\le36TN^2\le s$.

For $p\in[a_j,2a_j]$ with $p\le1$, we have $4\le p b_j\le4p/a_j+p\le9$. All switches satisfy $pN\ge4T$. The [surviving-pair estimate][pairs] now gives

$$
pN\le9(m_j+1)\le3960\sqrt{E_h(p)}+297.
$$

As $pN\ge600$, this implies $pN\le8000\sqrt{E_h(p)}$. The other terms can have completely different block sizes. The estimate needs the pair-block condition only for the selected term.

**Make the minimum exact.** For $t=s-L(h)>0$, let $f=h\lor(y_1\land\cdots\land y_t)$ on fresh bits. If $t=0$ use $h$. Unused inputs bring the dimension up to $n$. Using a minimum formula for $h$ costs at most $s$ in total. For the reverse inequality, first fix unused inputs to zero. When $t>0$, fixing the new bits to zero leaves $h$, and fixing the old bits to zero leaves the conjunction. These two projections of *any* candidate formula divide its literal occurrences between them. They need at least $L(h)$ and $t$ leaves respectively. This proves equality for the minimum itself.

Under the [product restriction law][law], the new conjunction is forced to one with probability $((1-p)/2)^t\le1/2$ for $t>0$. Otherwise the remaining new inputs can be set to zero, recovering the restricted $h$. This event depends only on fresh bits. Hence $E_f(p)\ge E_h(p)/2$, also true when $t=0$. Since $s<36T(N+1)^2\le144TN^2$ and $144\cdot2\cdot8000^2<2\cdot10^{10}$, the claimed strict bound follows.

## How much uniformity the proof does give

For all sufficiently small $\varepsilon$, there is a list of $O(\varepsilon^{-74736})$ rates depending only on $\varepsilon$ such that at least half work for **each** function. This follows by keeping the average in the [earlier scale calculation](../../v1-audit/151/README.md#independent-check-of-the-gain). A larger list even lets any prescribed $\lfloor\varepsilon^{-4}\rfloor$ functions of possibly different lengths share one rate, with the original $M$.

Use the [internal parameters][parameters] with $u=\varepsilon/(2\cdot3507 C_0)$ in place of the internal epsilon, $\eta=u^{12}$, $W=2^{513}u^{-6204}$, $\gamma=2^{-513}u^{6228}$. Set $K=\lceil131073\gamma^{-12}\rceil$ and $p_i=\gamma^{2i+1}$ for $0\le i<K$. Then $1+2\,\mathrm{price}\le\eta K$ since $\mathrm{price}=65536\eta/\gamma^{12}$ and $\eta/\gamma^{12}\ge1$. Also

$$
\log_2(W/p_i^2)\le\log_2 W+4K\log_2(1/\gamma)
=O(u^{-74736}\log(1/u))\le\varepsilon^{-400000}
$$

for sufficiently small $\varepsilon$. Thus $1/p_i\le W/p_i^2\le M$.

For a minimum formula $F$, the [loss sum][sum] gives mean loss at most $167 C_0\eta L(f)$. Each loss is nonnegative since the two [mass cutoffs][mass] count nested sets of nonnegative contributions, and band slack is nonnegative. By the [one-scale estimate][one] and [the small-formula case][cases],

$$
\frac{(E_f(p_i)-M)_+}{p_i^2}
\le 167 C_0 u L(f)+\frac{20}{u^{11}}\,\mathrm{loss}_i(F).
$$

Indeed the left side is zero when $L(f)\le W/p_i^2$. Averaging gives at most $3507 C_0 u L(f)=\varepsilon L(f)/2$. Every failing rate contributes more than $\varepsilon L(f)$. Constants never fail. For the simultaneous version use $u=\varepsilon^5/(2\cdot3507 C_0)$ instead. Since $5\cdot74736=373680<400000$, the original $M$ still suffices. The fraction of bad indices per function is now at most $\varepsilon^4/2$, so a union bound gives the shared choice.

## Why this leaves the majority result intact

The [lower estimate for a middle jump][survival] holds at **every** rate. It therefore applies at the function-dependent rate delivered by shrinkage. The [final comparison][comparison] uses the same rate on both sides. The [Theorem 3.3 application][application] needs only disagreement across two layers two steps apart. Strict majority has that property at $\lfloor n/2\rfloor$ for $n\ge2$. The conclusion is the [stated][main] $\Omega(n^2(\log_2 n)^{1/500000})$ for ordinary formulas. The resistant functions above need not be majority or symmetric. The menu bounds do not identify the optimal number of rates or give an efficient way to select one.

## Replay

Run `sh replay.sh /path/to/crypto-notes` with upstream at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. [Menu.lean](Menu.lean) imports the original [formula syntax, evaluation and leaf count][formula] and Std. It proves exact additivity for disjoint formulas with neutral assignments, the exact conjunction size, and recovery after fixing fresh variables. Its minimum certificate states attainment and minimality directly, equivalent to the [attained infimum][attained]. It also checks the homogeneous integer version of the linear estimate and the constant margin. The script builds only the core definition and audit file, rejects proof placeholders and compares the [axiom log](expected.log). The real inequalities, probability arguments, dimensions, and transfer from the upstream lemmas are by hand.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/parity.tex#L9-L20
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/limits.tex#L9-L11
[sizes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Definitions/Formulas.lean#L18-L28
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Statements/Formulas.lean#L10-L25
[resists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Statements/Formulas.lean#L67-L72
[range]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Sanity.lean#L91-L103
[core]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Limits/Resisting.lean#L21-L38
[blocks]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Limits/Resisting.lean#L128-L150
[core-size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Limits/Resisting.lean#L104-L126
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Limits/Resisting.lean#L80-L102
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Statements/Sanity.lean#L27-L31
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage/Parameters.lean#L16-L49
[sum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage/Scales.lean#L30-L56
[mass]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage/Mass.lean#L16-L43
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage/OneScale.lean#L49-L53
[cases]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/ParityShrinkage.lean#L29-L47
[survival]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions/Survival.lean#L28-L46
[comparison]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L23-L58
[application]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L126-L141
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/intro.tex#L7-L17
[formula]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Formula.lean#L9-L41
[attained]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Background/FormulaSize.lean#L117-L124
