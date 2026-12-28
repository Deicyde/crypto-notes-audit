# Note 191 — exact membership with one variable integer entry

**The three main statements pass this check.** On the prescribed inputs the matrix and vector questions have the same answer. [Outside that sequence](#where-the-equivalence-stops-even-for-the-original-alphabet) the same fixed alphabet gives infinitely many different answers. A stronger test of Theorem 1.2(a) is whether the reduction can specify the exact product, including its scalar, when three entries of the target are fixed. It can. For one fixed finite alphabet of invertible rational $2\times2$ matrices, membership is undecidable even for targets

$$R_X=\begin{pmatrix}X&8c\\128&8\end{pmatrix},\qquad X>128c,\quad X\text{ odd},$$

with a fixed positive integer $c$. The targets are positive, primitive integer matrices of positive determinant. The generators have positive determinant and odd denominators. The same alphabet works for the other two problems, with a fixed starting vector and only one changing target coordinate.

This is a deduction using a **modified** alphabet, with an exact characterization on the whole integer line below. The [earlier mortality check](../../decision-problems/OneEntry.md) varies a singular input generator. Here every generator is fixed and the varying matrix is the **nonsingular target**. The [earlier affine-line check](../../v1-audit/191/README.md) concerns dimension three.

## What the pinned statements actually require

Compare the [paper][intro], [formal statements][statements] and [definitions][defs]. Semigroup products are nonempty, with repetitions allowed. A promise restricts the inputs on which a decision procedure must answer correctly.

* **1.1.** The integer alphabet is fixed before the rank-one input. In [Proposition 5.1][prop], $vu^\top$ is nonzero and singular. [Clearing denominators][clear] preserves zero products, positive determinant for the nonsingular letters and rank one for the singular letter. The [general gap lemma][gap] allows consecutive singular letters. For the actual reduction, even a possibly empty intervening word with $u^\top Wv=0$ must have [exactly three switches][three]. An empty gap cannot cause a false positive.
* **1.2.** [One fixed rational alphabet][common] works for all three problems. The [forward map][equiv] produces **equality** $W=T$. The converse needs only the projective test. Clearing arbitrary denominators preserves projective actions but can destroy equality of matrices or vectors. [Corollary 5.5][register] retains the graph constraints and uses distinct endpoints and a nonempty run.
* **1.3.** The [actual intermediate claim][sl3] asks for halting with **both counters zero**. The proof chooses a machine with exactly this property on halting. The [wrapper argument][wrapper] recovers a nonempty path after removing redundant factors. The final integer $3\times3$ generators and targets have determinant one and bottom row $(0,0,1)$. The same reduction therefore meets both input promises. This argument uses a different construction from the one below.

## Exact criterion on the integer line

Use any two-counter machine $M$, and the [allowed numbering and primes][choices] with initial vertex numbered 0 and `Left` numbered 1. Index the four primes by $j=1,\ldots,4$. Set

$$p=\prod_j p_j,\quad K=8p^4,\quad J=p^7,\quad b=256K-15,\quad c=272K-16,\quad
\mu(x,-N)=\prod_{j=1}^4 p_j^{8(x-jN)}.$$

Write $H_M(N)$ for halting from the initial control state with counters $(\nu_2(N),\nu_3(N))$, with no restriction on the final counters. For the alphabet constructed below and **every integer** $X$,

$$R_X\text{ is a product}\quad\Longleftrightarrow\quad
X=128c+p^3b^2\mu(x,-N)
\quad\text{for some integers }N\ge1,\ x\ge4N\text{ with }H_M(N).$$

The two parameters are unique when they exist. The valuations at $p_1,p_2$ of $(X-128c)/(p^3b^2)$ give $8(x-N)$ and $8(x-2N)$. Choose the [fixed machine with undecidable halting][machine] and set $N=2^n,\ x=7N$. These are computable targets in the stated promise, since all multipliers in $p^3b^2\mu(x,-N)$ are odd and $\det R_X=8(X-128c)$. Their membership answers exactly whether $M$ halts on input $n$. This uses computability, with no polynomial bound on output length.

### The fixed alphabet and a scalar check

Use the [inner edges][edges] and [original matrices][matrices] $A_e=U_{\rm dst}g_eU_{\rm src}^{-1}$. Read words in action order, so later letters multiply on the left. Put

$$B=\begin{pmatrix}-15&-16K\\-16&-1\end{pmatrix},\qquad
T(y)=U_1\begin{pmatrix}Jy/K&-16Jy\\0&1\end{pmatrix}.$$

Replace each $A_e$ by $\lambda_e B^{-1}A_eB$. Use $\lambda_e=2b$ on the switch from phase 0 to 1, $2$ on the other two switches, and $1$ elsewhere. This keeps the [edge count bound][size] of $4r+8$ for $r$ rules. We have $\det B=-b$ and

$$8b\,T(y)B=BR_X,\qquad y=\frac{X-128c}{p^3b^2}.$$

All scaled letters are integral at 2. Indeed the [edge formulas][matrices] give multiplier valuation $-1$ on switches and zero otherwise. The constant terms have a factor 16. Wrappers and $B$ reduce to the identity modulo 2. Each new letter therefore has top row $(1,0)$ modulo 2. Its determinant has 2-adic valuation one on switches and zero otherwise. A word equal to $R_X$ forces odd $X$, then exactly three switches by its determinant. This also excludes the empty product. If an alphabet entry has multiple edge descriptions, take any realizing word of edges.

### Recover the input from a successful word

Write $W$ for its unscaled, unconjugated product. At this stage $W$ is only known to be proportional to $T(y)$, since the three switches might have repeated a type. In particular $U_1^{-1}W$ sends the affine point $16K$ to zero.

Prepend a **test edge** at the initial vertex with step $(0,1)$ and mark 16. Append one at `Left` with step $(-1,0)$ and mark zero. These two edges are used only in the proof. They meet [`Steady`][steady] and introduce no switch. Their unwrapped affine maps send zero to $16K$ and zero to zero, respectively. Thus the [unwrapped product][path] of the enlarged sequence fixes zero. The [no-jump theorem][nojump] applies to the cut into maximal paths, exactly as in the [original cut proof][three]. It gives a path. [The tie argument][ties] then gives balance of all its marks. Consequently the original word goes from the initial vertex to `Left` and uses each switch once. Its total scalar is **exactly $8b$**, so $W=T(y)$.

Translate the walk to put the initial 16 mark at the origin. All negative marks lie on one vertical line $x=v$ or on a rightward sweep $y=h,\ x>v$. There is a first turn because the initial vertex is `.X (some M.start)`, the first switch starts at `.X none`, and reaching that vertex requires a turn and an exit. Both the origin and the first turn $(7k,-k)$, $k\ge1$, must be covered. If the origin lies on the rightward sweep then $h=0$ and $v<0$, leaving the turn uncovered. Hence $v=0$ and $h=-k$. This recovers $N=k$ without a prescribed terminal position.

Raise the coordinates by $N$ so the sweeps are on the axes. From $(0,L)$ with $L>0$, the next turn at $(7a,L-a)$ must have $a=L$. The subsequent exit has positive height, so lies on the vertical axis. The [operation table][ops] and [counter invariant][pack] now force the actual computation from the two valuations of $N$. The first switch requires halt. The inner displacement is $(x,-N)$ for some integer $x$. Its multiplier is $J\mu(x,-N)/K$ by [the path formula][path], so $y=\mu(x,-N)$. Since $p_4$ does not divide $b$ (it exceeds 81 and $b\equiv-15\bmod p_4$), integrality of $X-128c$ requires $3+8(x-4N)\ge0$, hence $x\ge4N$.

Conversely, given the halting computation, follow [the paper's walk][walk] starting at height $N$ with mark 16. The successive heights strictly increase. Erase the vertical marks down to zero, sweep right through every horizontal mark and as far as necessary to reach at least $x$, then switch and move left to $x$. All marks cancel. The inner unwrapped affine map has the required multiplier and sends $16K$ to zero, fixing its constant term. Thus $W=T(y)$ and the rescaled product is $R_X$.

## The same alphabet for vectors and points

At $N=2^n,\ x=7N$, substitution of the [first and last moves][edges] in the [original target][data] gives exactly $T(y)$. In fact $Q$ has first row $(\mu(0,N),17K)$ and bottom row $(0,1)$, while $P$ is the affine matrix with first row $(\mu(-7N,N),-J)$ times $U_1^{-1}$. Take $z=(K,-c-1)^\top$. Then $Bz=b(17K,1)^\top$ is proportional to the original input vector and

$$R_X z=(KX-8c(c+1),-8b)^\top.$$

A projective hit implies the original [projective condition][equiv] because all extra scalars cancel. Halting supplies exact matrix equality, hence exact vector equality as well. The vector assertion applies to this reduction sequence. The whole-line characterization above concerns matrix membership only.

### Where the equivalence stops, even for the original alphabet

The [source reduction][equiv] gives the same answers on its selected inputs. For the **same fixed machine with undecidable halting**, there are infinitely many other positive odd integers $y$ for which the original alphabet takes $(17K,1)^\top$ to $T(y)(17K,1)^\top$, yet no product equals $T(y)$. For the modified alphabet the same examples give vector and projective hits at $R_X$ with **no matrix hit**, still with odd $X>128c$.

There must be a halting input, since the empty halting set is decidable. Choose one corresponding [bouncing path][edges] from the initial vertex to the halting vertex. Before taking its first turn, insert any number of additional descent loops. At the end take the three switches with **no erasing steps**. These are all words in the alphabet. They only have to follow edges, so there is no obligation to make the turns on the axes.

Track the first coordinate after removing the current wrapper and dividing by the current phase scale. It starts at 17. The [edge map][matrices] replaces its value $t$ by $\mu(\Delta)t+m$ for step $\Delta$ and mark $m$. Every bouncing step increases all four forms $h_j$ strictly by [steadiness][steady]. Its multiplier is therefore an odd integer greater than one, divisible by all four primes. The marks are zero or 16, and the final exit has mark 16. Just before switching, $t$ is positive and odd with $t\equiv16\bmod p_j$ for every $j$. Adding initial descents strictly increases it. The switches then give

$$y=\mu(0,1)t,\qquad \nu_{p_j}(y)=8j.$$

The output is $U_1(Jy,1)^\top=T(y)(17K,1)^\top$. Each switch occurs once, so the change of basis and the factor $8b$ transfer the vector equality to $z$ and $R_X$ for $X=128c+p^3b^2y$.

For the original alphabet, an exact hit at $T(y)$ would have three switches. Indeed the determinant has 2-adic valuation $-3$ for odd $y$ and [each switch contributes $-1$][orders]. The same two test edges, no-jump argument and first turn then force $y=\mu(x,-N)$ for some $N\ge1$. This would make the first two valuations **decrease** by $8N$, whereas they increase from 8 to 16. The whole-line criterion excludes $R_X$ for the same reason. This checks precisely why the implication back to membership in Proposition 5.1 depends on the prescribed targets.

## Replay and limits

Run `sh replay.sh` with elan, Lean 4.34.1 and Python 3.9+. The runner checks 26 axiom reports with strict warnings and rejects proof placeholders. See the [Lean reports](expected.log) and [finite output](expected-python.log).

* [Algebra.lean](Algebra.lean) checks the change of basis after clearing equation denominators, the test edges, determinants and vectors. [Switch.lean](Switch.lean) proves the count for arbitrary products given the single-letter numerator invariants and an odd common denominator.
* [Geometry.lean](Geometry.lean) checks the two axes, all six landing rules and the arithmetic bounds. Optionally run `python3 -B source_match.py /path/to/crypto-notes` at the pin. It verifies both source hashes and the copied operations, with `ℕ` written `Nat`.
* [Separation.lean](Separation.lean) checks the normalized register recurrence, strict growth, last exit, exact power test, incompatible valuations and the vector identity with a common denominator cleared.
* [check.py](check.py) multiplies the modified rational matrices exactly on 64 one-state paths, including 16 just below the integral threshold. It tests 32 damaged paths with three switches and every word of length at most three for one 12-letter example. It also checks 63 vector hits and their incompatible valuations on both alphabets. The proof excluding all alternative words is given above.

The connection to the upstream path lemmas, the full reduction and the computability conclusions are written arguments. These standalone checks do not rebuild the upstream project. The generators remain rational. The integer restriction on targets does not turn this into an integer-generator membership result.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/intro.tex#L9-L36
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Statements.lean#L13-L37
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Definitions.lean#L6-L29
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L5-L18
[clear]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Denominators.lean#L15-L61
[gap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/Background/Semigroups.lean#L46-L50
[three]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L199-L223
[common]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo.lean#L84-L101
[equiv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Reduction.lean#L19-L68
[register]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Register.lean#L66-L81
[sl3]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3.lean#L24-L46
[wrapper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Wrappers.lean#L139-L156
[choices]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L17-L45
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo.lean#L25-L28
[edges]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Graph.lean#L101-L127
[matrices]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L49-L98
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L100-L111
[steady]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Graph.lean#L137-L172
[path]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L147-L166
[nojump]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Order.lean#L95-L122
[ties]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Ties.lean#L193-L218
[ops]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Graph.lean#L53-L79
[pack]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Walk.lean#L17-L37
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/two-by-two.tex#L78-L91
[data]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L183-L213
[orders]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/TwoByTwo/Matrices.lean#L115-L132
