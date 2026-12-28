# Note 196 · What happens after conditioning on a very rare parity?

**The [earlier claim][review] holds.** For the constant $C$ chosen in the [formal proof of Theorem 1.4][proof], put $\varepsilon=C/n$. Keep the same hypotheses, length and exponent. If the product law $\rho$ gives positive probability $c$ to the parity of $g$, then

$$
\left|\frac{n!}{2}\Pr_\rho[X=g\mid\operatorname{sgn}X=\operatorname{sgn}g]-1\right|
 \le \varepsilon,\qquad
 \text{and even}\quad \le \frac{\varepsilon}{2-\varepsilon}
 \quad \text{when } \varepsilon\le1.
$$

The first bound holds at every eligible degree. For the [displayed final-stage constants][final], [a further calculation](#the-stronger-rate-at-the-displayed-witness) gives a bound of $(C/n)^{49}$. All three estimates require only $c>0$, with no quantitative lower bound. When $\varepsilon<1$ every permutation of that parity has positive probability. When $\varepsilon\ge1$ the first bound alone gives no such guarantee.

The [paper][paper] and the [formal conclusion][statements] give an additive estimate after scaling by $n!$. It says $|n!\rho(g)-2c|\le\varepsilon$ because $2c=1+\mathbb E_\rho[\operatorname{sgn}]\operatorname{sgn}g$. Dividing this bound by $2c$ can lose an arbitrarily large factor. [One law can even miss half the odd permutations][example] while passing every tuple test and having arbitrarily small signed error. The stronger conclusion uses the ordered product in the proof. Theorem 1.4 and its use in Theorem 1.1 survive this check.

## How the factor of c appears

Use the [original convolution and signed estimate][defs] for two independent blocks with laws $\mu,\nu$. These can differ, and we never interchange the factors of the group product. Write $M=n!$, $s(h)=\operatorname{sgn}h$ and fix a target $g$. Set

$$
a_h=\mu(h),\qquad b_h=\nu(h^{-1}g),\qquad
A=\mathbb E_\mu s,\qquad B=(\mathbb E_\nu s)s(g).
$$

The change of variable $h\mapsto h^{-1}g$ is a bijection with inverse $k\mapsto gk^{-1}$. Both arrays sum to one, with sign means $A$ and $B$ respectively. We have $|Ma_h-1-As(h)|\le\varepsilon$ and the corresponding inequality for $b,B$. For $\rho=\mu*\nu$, $\rho(g)=\sum_h a_hb_h$ and $2c=1+AB$ by independence.

For odd $h$, multiply the bound on $b_h$ by $a_h$. For even $h$, multiply the bound on $a_h$ by $b_h$. The total subtracted baseline is
$(1-B)(1-A)/2+(1+A)(1+B)/2=1+AB$. Thus

$$
z=\left|M\rho(g)-1-AB\right|\le
\varepsilon\left(\frac{1-A}2+\frac{1+B}2\right).
$$

Exchanging the two **arrays** gives the reversed orientation. Taking the smaller bound gives $z\le\varepsilon u$ with $u=1-|A-B|/2\in[0,1]$. Now

$$
2c=1+AB=2u-u^2+(A+B)^2/4\ge u.
$$

This proves $z\le 2c\varepsilon$, including the null case. [Lean checks the group calculation][group] and [the actual conditioning and support statements][cond] separately. We divide only for $c>0$. The source [leaves the original law unchanged][null] on conditioning on a null event.

For $n\ge2$ the signs sum to zero by pairing with a transposition. Thus each parity has $M/2$ elements, and expanding gives

$$
M\big(M\rho(g)-1-AB\big)
=\sum_h (Ma_h-1-As(h))(Mb_h-1-Bs(h)).
$$

Hence $z\le\varepsilon^2$. If $0\le\varepsilon\le1$, then $2u-u^2\ge(2-\varepsilon)\min(u,\varepsilon)$. For $u\le\varepsilon$ use $2-u\ge2-\varepsilon$, and otherwise use $(u-\varepsilon)(2-u-\varepsilon)\ge0$. Combining the two bounds on $z$ gives [the sharper estimate][sharp]. The [equality examples][example] concern unrestricted two-block estimates. There is no claim that a long product attains them.

## Why two blocks fit without changing C

The [public audit][earlierlength] uses the [particular final-stage constants][final], including a term $50r$, to fit 25 blocks. For the two conditional estimates in the opening display we need only two. The argument works with **any** witnesses $r,C_0$ of the formal final stage. For $n\ge1$ and every ordered list of $r$ or more laws mixing $\lfloor n/3\rfloor$ points, that stage gives signed error $C_0/n$. The [formal outer proof][proof] takes $C=\max(2r,C_0)$.

Let $H=(\log n/\log t)^{30\log n}$. Rounding this up before multiplying by $2r$ could exceed the available budget $CH$. Instead retain the integer $q$ from [the doubling lemma][integer]. It gives one $q$ for all lists at these $n,t$. Every sublist of at least $2^q$ input factors mixes $\lfloor n/3\rfloor$ points, and

$$
\frac{q}{43\log n}\le\log\log n-\log\log t
\quad\Longrightarrow\quad
2^q\le H
\quad\Longrightarrow\quad
2r\cdot 2^q\le CH .
$$

The first implication uses $43\log 2\le30$. The original [threshold][defs] gives $2\le t\le n$, so both logs are positive. There is no extra $3t\le n$ hypothesis here. The doubling lemma allows $q=0$ when $3t>n$.

Use [the original splitting lemma][split] to get exactly $2r$ consecutive pieces each of length at least $2^q$. It preserves their ordered product, including any excess factors. Apply the last stage to all pieces together to recover the original additive guarantee. Apply it also to the first and last $r$ pieces separately. Each half satisfies the signed estimate with $\varepsilon=C/n$. The two-block calculation now gives the conditional guarantee. [The checked theorem][joint] retains both estimates at this same witness. The argument uses the intermediate results behind the existential theorem. It makes no claim about an arbitrary constant known only to satisfy the final additive statement.

A zero-mass parity remains possible, as in [our earlier walk](../sign196/README.md). The [support lemma][support] needs only the favored parity, and the [diameter proof][diameter] allows one extra forward letter. No fixed-length reachability of both parities follows.

## The stronger rate at the displayed witness

For $n\ge2$, the product $\rho_k$ of $k\ge2$ independent blocks of signed error at most $\varepsilon$ satisfies both

$$
|M\rho_k(g)-2c|\le\varepsilon^k,\qquad
|M\rho_k(g)-2c|\le 2c\,\varepsilon^{k-1}.
$$

Here $c$ is the output mass of the parity of $g$. The [earlier many-block estimate][earlierrate] has an additional factor $k$ in the relative bound. We can remove it by using cancellation on just one parity at a time.

The two-block calculation gives the base case. For the induction, take $a$ from the first $k$ blocks and $b$ from one additional block in the same order as above. Put $R_a(h)=Ma_h-1-As(h)$ and define $R_b$ analogously. Each residual sums to zero on each parity separately, since the baseline has exactly the same total mass there. The new scaled error before taking absolute values is $\sum_h R_a(h)R_b(h)/M$. The uniform bounds $\varepsilon^k$ and $\varepsilon$ immediately give the next additive estimate.

For negative signs use $|R_a|\le(1-A)\varepsilon^{k-1}$ and $|R_b|\le\varepsilon$. This contributes at most $(1-A)\varepsilon^k/2$. For positive signs replace $R_b$ **inside this sum** by $Mb_h$. This is exact since the removed term is constant there and the sum of $R_a$ there is zero. Nonnegativity of $b$ and $|R_a|\le\varepsilon^k$ give at most $(1+B)\varepsilon^k/2$. Reverse the sign convention to get the other orientation. Taking the better one gives at most $u\varepsilon^k\le 2c\varepsilon^k$ for the new output. [The induction][many] allows every block law to be different.

For the [specific upstream choice][final], $r=4\cdot2^{40}$ and $C_0=\max(50r,(N!+2)N)$ for an unspecified cutoff $N$. Hence $C=C_0$. The same integer split fits **50** blocks, since $50r\,2^q\le CH$. [The corresponding specialization][fifty] gives conditional error at most $(C/n)^{49}$ at the original theorem length. When $C/n>1$, use the first estimate of this review instead. The exponent 49 reflects this proof's choice of block count. No optimality is asserted.

## A numerical check with almost no odd mass

[chain.py](chain.py) multiplies nonidentical laws in order using integer weights on $S_3,S_4,S_5$. For $d=10^{-60}$ take $F_{ij}(g)=n[g(j)=i]-1$ and

$$
M\mu_{ij}(g)=1+(1-d)s(g)+dF_{ij}(g).
$$

Each parity has the same fraction $1/n$ of successes of $g(j)=i$, so each step has signed error $\varepsilon=(n-1)d$ and odd mass $d/2$. Its full-tuple collision score is $2-2d+nd^2\le2$. The laws for $(i,j)=(0,1),(1,2)$ do not commute. Chain the pairs $(0,1),(1,2),\ldots$ cyclically modulo $n$. Normalized convolution sends $F_{ij},F_{j\ell}$ to $F_{i\ell}$, since $h(j)=i$ and $(h^{-1}g)(\ell)=j$ together require $g(\ell)=i$ and then hold with probability $1/n$ for uniform $h$. Thus at step $k$ the sign bias is $(1-d)^k$ and the scaled residual is $d^k F_{0,k\bmod n}$. At step 50 the odd mass lies in $(0,25d]$.

[The exact enumeration](chain.log) checks all 7,350 target probabilities over prefixes 2 through 50. Both bounds hold, yet each prefix has an odd target whose conditional error exceeds $\varepsilon^k$. Applying the additive rate unchanged after conditioning really can fail for arbitrary blocks. These degrees are below the paper's threshold. The examples test the product calculation only.

## Reproduction and limits

[Rare.lean](Rare.lean) imports the original sign module, including the source probability laws, convolution, mixing, threshold and signed estimate. The two-block results and the induction on the number of blocks require no upstream mixing theorem. For the length argument, the two explicit premises are the conclusion of [exists_doublings][integer] and [ThirdToWholeGroup][statements], proved in the source by [third_to_whole_group][final]. The [main file][main] records the named final statements. The [runner](replay.sh) checks the two signatures against the pinned text, the frozen whole-group statement and the verbatim proof of the list splitting lemma. It then compiles the new deduction with warnings as errors and compares [the expected reports](expected.log) with fresh output. [The isolated run](verified.log) records the same reports. It also replays the integer test and compares its separate log. The witness choice at the displayed constants is read from the upstream proof. This replay does not rebuild the two upstream stage proofs.

Use the pinned source checkout and the audit checkout as absolute paths in SOURCE and AUDIT.

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build GroupDiameter.Sign
lake env sh "$AUDIT/audit-dec27/rare196/replay.sh" "$SOURCE"
~~~

[review]: https://github.com/Deicyde/crypto-notes-audit/blob/07adfc1963c13b32335667c60d438c0d337676ea/v1-audit/196/Review.md#L1-L5
[example]: https://github.com/Deicyde/crypto-notes-audit/blob/07adfc1963c13b32335667c60d438c0d337676ea/v1-audit/196/Review.md#L7-L33
[earlierlength]: https://github.com/Deicyde/crypto-notes-audit/blob/07adfc1963c13b32335667c60d438c0d337676ea/v1-audit/196/Review.md#L35-L45
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/WholeGroup.lean#L116-L133
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/tex/intro.tex#L39-L63
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Statements.lean#L79-L95
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Definitions.lean#L26-L73
[group]: Rare.lean#L71-L135
[cond]: Rare.lean#L137-L154
[null]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Conditioning.lean#L11-L36
[sharp]: Rare.lean#L177-L264
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/WholeGroup.lean#L96-L114
[integer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Third.lean#L27-L57
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Third.lean#L14-L25
[joint]: Rare.lean#L309-L375
[support]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Sign.lean#L40-L59
[diameter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Diameter.lean#L49-L60
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000196-symmetric-group-diameter/lean/GroupDiameter/Main.lean#L22-L29
[earlierrate]: https://github.com/Deicyde/crypto-notes-audit/blob/07adfc1963c13b32335667c60d438c0d337676ea/v1-audit/196/Review.md#L47-L57
[many]: Rare.lean#L392-L527
[fifty]: Rare.lean#L540-L568
