# Note 185 · Which parts of the cut discrepancy survive relabeling?

**The original [count comparison][counts] and [optimality argument][opt] survive.** Fix a list of up to $2^{72}$ reorderings of the quadratic labels. At each proof position one may independently swap sides and pick any reordering from the list. The fraction of variable cliques where the printed constant optimum disagrees with any qualifying formal bisection stays within $2^{-50}$ of one half.

There is a limit to what graph counts establish. Combining repeated occurrences in the printed tests cannot erase the count gap on this input. A different legal presentation of the same constraint **can** erase it, even when the Lean construction is left unchanged. In [the degree calculation](Degrees.md) the thresholds, optimum values and graph orders agree exactly at a common list length. The aligned bisections still disagree.

## The claim being checked

The [paper's Theorem 1.1][paper], [Lean proposition][formal] and [named proof][main] require one polynomial-time map taking a circuit to a graph and an integer threshold. Yes-instances have a bisection of cost at most the threshold. Every no-instance bisection must cost strictly more than $1+2^{-89}$ times that threshold. Lean also requires even order. The [deduction from the equations][deduction] uses each system's own [mean gadget constant][constant], floor and cost bounds. It never applies the other map's threshold to its graph.

Take the satisfiable circuit returning its only input, with the [comparison's common coordinates][projection], cube dimension two and $q=4^{91}$. There are no gates, and only input one satisfies the circuit. The [printed equations][rows] admit the constant symbol $(1,1,1,0)$. Its evaluation signs give an optimal bisection, the **same word at each proof position**. The [formal equations][equations] require different values on the two dedicated constant wires. The result below leaves the formal bisection free to use any assignment, any tie-breaking and any auxiliary placements. Work before conversion to cubic graphs and undo the final numbering of the variables as pairs $(x,p)$.

## How much freedom in the correspondence?

A *word* here assigns one sign to each quadratic function $p$. Fix any list of $L$ words. At each formal position $x$ choose one of the words and an arbitrary overall sign for it. Even the list may be tailored to the formal cut. Let $h$ be the fraction of disagreements between that array and the formal variable signs. If the formal cut costs at most $1+2^{-89}$ times its threshold, then

$$
|1-2h|\le\sqrt{18L/q}+20480e,\qquad
e=\frac{\text{cut cost}}{\text{row count}}-H_0<2^{-64},
$$

where $H_0$ is the mean gadget constant plus $11/512$. In particular $|h-1/2|<2^{-50}$ for $1\le L\le2^{72}$. This covers an arbitrary permutation of positions and any one global permutation of the quadratic labels. It even allows choosing a different one from that many permutations at every position, since the printed word was constant across positions. An arbitrary permutation of all variable cliques need not respect this structure.

**Proof.** Use the [cut estimate and refined first-coordinate bound][paired] with the original [threshold and split-clique tests][cut]. For clarity, the inputs from that argument are

* All variable cliques are intact. There is a decoded table $f$ with rejection $\rho$, an invalid fraction $\beta$ and a prediction error $d$, with $e\ge \rho/2048+d/10+\beta/200$.
* Up to a global swap, the variable signs differ from decoded signed characters on at most $4d$ of the variables. Valid characters at $x$ are $p\mapsto\pm(-1)^{p(f(x))}$.
* The decoded first coordinate equals a repaired function $a(M_1)$ except on at most $10\rho$ of positions. By [the identity and distance argument][projection], $a$ takes both prescribed wire values, and each fibre has density at most $18/q$.

Discard invalid rows and rows with a wrong first coordinate. Here a row means one proof position, with one entry per quadratic function. On each retained row use the signed character, absorbing all chosen side flips into its sign. Set discarded rows to zero. Write $u_x(p)$ for the result. This changes the correlation with the chosen words by at most $\beta+10\rho+8d\le20480e$. A discarded row costs at most one in correlation, and a sign disagreement on a retained row costs two.

If two repaired first coordinates differ, the two retained rows are orthogonal. Adding a binary linear function separating their symbols permutes the quadratic functions and negates each summand of the inner product. Let $N$ be the number of positions, $m$ the number of quadratic labels, $j(x)$ the chosen word and $U_j=\sum_{x:j(x)=j}u_x$. Expanding gives

$$
\sum_j\|U_j\|_2^2\le (18/q)N^2m .
$$

Indeed, for each $x$ at most $18N/q$ indices including itself can contribute, each by at most $m$. The words have combined squared norm $Lm$. Cauchy–Schwarz and division by $Nm$ give the claim. For the numerical specialization the square root is less than $2^{-52}$, and $2^{12}+20480<2^{15}$. All these estimates are unchanged by exact repetition of the equation lists.

**Where this stops.** If completely unrestricted position-dependent permutations are allowed, two honest optima can agree on every variable sign. For the printed constant $z_0$ and an honest formal symbol $z_x$, relabel each quadratic $p$ at $x$ as $p_x(z)=p(z+z_0+z_x)$. Translation preserves quadratic degree and is an involution in characteristic two. Now $p_x(z_x)=p(z_0)$. This matches these assignments only. It gives no graph isomorphism or common proof table. The previous [two-cut comparison][paired] concerns fixed label alignment and allows both cuts to vary.

## Combining equal addresses in the original printed tests

Keep Lean fixed. In any printed row one may partition the displayed summands at each address, adding together terms in the same part and keeping zero pads. Even allow the three terms of the printed left side to be separate. Here we never split an individual coefficient, insert new canceling terms or change the sampling. As usual the resulting slot marginals must be uniform for use as a PCP.

Write $r_G,r_L$ for the proportions with right side one among the length-5610 rows. The [previous counts][profile] give, conditional on a nonzero trace scalar, printed vanishing probability $P\ge 1/q^2$ and formal probability $L_0\le 1/(2q^2)+21/q^3$ of a right side one. The latter bound remains valid at any larger formal field size $q'$, by substituting $q'$ in both decreasing terms.

* In the printed vanishing branch a one requires $T=O=0$ in the [one-input formula][counts]. Then all three left-side coefficients vanish separately. The two fourth-coordinate terms either remain two nonzero traces or cancel at a common address. In either case the parity of the number of zero slots remains odd. No grouping loses a one here.
* The [other tests][rows] with right side one at nonzero scalar are the three consistency tests and homogeneity. Consistency can lose a one only when the two addresses coincide, which requires equal independent certificate vectors. Homogeneity with multiplier one cancels completely if merged and keeps right side one. For any other multiplier the addresses coincide only at the zero vector. By [the certificate dimension][dimension] $R\ge3s=6$, so these four possible losses sum to $Z\le4/q^6$. Additivity and both degree tests start at zero. At scalar zero all eleven traces vanish regardless of grouping.

The original contribution from consistency, homogeneity and the zero scalar is $1/2+1/(2q)$, at least its counterpart for $q'\ge q$. Therefore

$$
8(r_G-r_L)\ge (1-1/q)(P-Z)-L_0 > 1/(4q^2).
$$

[The arithmetic check][merge] uses only $Z\le4/q^3$ and $q\ge128$. The [printed choice][field] has $j=91$. Even the [formal size inequality][size] for error $2^{-64}$ forces $2^j\ge5\cdot5610^2\cdot2^{63}>2^{90}$, so the formal choices in that proof have $q'\ge q$. The [two low-degree counts][profile] still distinguish the graphs under arbitrary exact repetitions. At common length the strictly larger printed auxiliary count still implies a strictly larger bisection optimum and bisection threshold by the [integer difference argument][counts]. This reasoning concerns the displayed terms. [Redistributing a polynomial](Degrees.md) changes the premise.

## Checks and scope

[Menu.lean](Menu.lean) checks the finite correlation calculation, cancellation by a permutation, the constants and the grouping margin using integer counts. It starts from the stated fibre, decoding and error bounds. [Slots.lean](Slots.lean) checks the identities for the separate degree comparison. The transfer from the actual probability distributions to those hypotheses is written mathematics. The [finite tests](check.py) exercise the calculations at small parameters, including all 52 partitions of five terms over the four-element field. They do not construct the full graphs.

Use Lean 4.34.1 with the pinned source's Mathlib dependencies built, and Python 3.10 or later. Set `AUDIT` to the absolute path of the audit checkout. From the source project at `notes/000017-index-of-encryption-and-complexity-notes` run

~~~sh
lake env sh "$AUDIT/audit-dec27/recheck185/replay.sh"
~~~

The [runner](replay.sh) compiles in a fresh directory with warnings as errors and compares [21 axiom reports](expected.log) and [the finite checks](check.log). The [isolated replay](verified.log) records the same Lean output. It does not rebuild the source projects.

[counts]: https://github.com/Deicyde/crypto-notes-audit/blob/b4d40cc7ba0086986739f3fce354dda316a5ff44/v1-audit/185/Counts.md#L3-L107
[opt]: https://github.com/Deicyde/crypto-notes-audit/blob/643b8f7e873f3662c68290d4bba78b1f0ed9f681/v1-audit/185/Optima.md#L1-L88
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/intro.tex#L8-L20
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Statements.lean#L14-L24
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Main.lean#L17-L28
[deduction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Bisection.lean#L66-L120
[constant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cost.lean#L19-L39
[projection]: https://github.com/Deicyde/crypto-notes-audit/blob/b4d40cc7ba0086986739f3fce354dda316a5ff44/v1-audit/184/Projection.md#L1-L48
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L22-L51
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean#L47-L58
[paired]: https://github.com/Deicyde/crypto-notes-audit/blob/e3d8ed5dc81ebde19c1ecbc8dec492be8b4d7223/audit-dec27/paired185/README.md#L13-L64
[cut]: https://github.com/Deicyde/crypto-notes-audit/blob/643b8f7e873f3662c68290d4bba78b1f0ed9f681/v1-audit/185/Optima.md#L53-L87
[profile]: https://github.com/Deicyde/crypto-notes-audit/blob/2352d090b7a1bdfd5ec6d3855a71bcb8352fbaf1/audit-dec27/counts185/README.md#L11-L82
[dimension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/minors.tex#L64-L68
[merge]: Menu.lean#L140-L158
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L121-L132
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L67-L79
