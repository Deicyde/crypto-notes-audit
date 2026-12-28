# Note 176 · Extending the real gates to unreachable inputs

**Clarification to our [finite circuit replacement][old].** The construction works. One must specify the output encoding of an original real gate even on input pairs that the circuit can never produce. Sending only the two infinities to finite endpoints can fail there. Clamping the output everywhere fixes this at no cost. [Theorems 1.2 and 7.2][claims] stand. The [upstream deduction][sourceproof] only compares values on actual rows and columns and does not require our circuit transformation.

The [Lean recheck][all] constructs a replacement on any finite set of assignments, including the entire Boolean cube for finitely many input bits. It uses at most twice the gate count and four times the original size. Every evaluated LP has a nonempty bounded feasible set, every wire is finite, and [all comparisons][table] survive. This is an existence theorem in the original circuit model. The choice of real constants and functions may depend on the circuit and the entire finite table. There is no bound here on bit lengths or on the time to find them.

## Where the distinction matters

The [paper][model] allows a real gate to compute any nondecreasing function of two extended real numbers. Its [Lean constructor][gate] requires a proof of monotonicity on **all** pairs. Both ports may use the same earlier wire. [The source clip function][clip] maps the two infinities to $\pm L$ and fixes every finite value. On a fixed finite set of values this preserves order and equality for sufficiently large $L$.

The [earlier audit][encoding] describes that encoding on values occurring in the circuit. It [explicitly extends the decoding monotonically][oldreal] outside the reachable range. The [preceding paragraph][score] and [its Lean check][oldrecoder] give a valid global recoder for a *single LP score*. They do not specify the output extension of an original two-input real gate. We clarify this last step. Reading the earlier encoding as a prescription only for reachable values is sufficient.

Feed one Boolean input into both ports of the function

$$
g(a,b)=\begin{cases}
0 & a\le 0,\\
H & a>0,\ b<1,\\
+\infty & a>0,\ b\ge1.
\end{cases}
$$

For $H>L>2$ this is monotone on all extended real pairs. Take $H=10,L=3$ for example. The only finite values reached anywhere in the two-gate circuit are 0 and 1, so the cutoff meets the stated margin. Any separate port decoders fixing these bits give the following results.

| Pair | Reachable | Original | Change only infinities | Clamp globally |
|---|---|---:|---:|---:|
| $(0,0)$ | yes | 0 | 0 | 0 |
| $(1,0)$ | no | 10 | 10 | 3 |
| $(1,1)$ | yes | $+\infty$ | 3 | 3 |

The last two pairs are ordered. The fourth column reverses them. Even a perfectly monotone decoder cannot repair this if the output map must fix **every** finite value. Increasing $L$ past 10 removes this particular witness. The bound on reachable values alone permits $L=3$.

## A single legal real gate

Write $E_L$ for [the original encoding][clip] viewed in the extended reals. Use the functions

$$
D_L(t)=\begin{cases}
-\infty &t\le -L,\\
t &-L<t<L,\\
+\infty &t\ge L,
\end{cases}
\qquad
S_L(z)=\max(-L,\min(L,z)).
$$

Replace $g$ by the single function $S_L(g(D_L(a),D_L(b)))$. All three functions in this composition are monotone and its output is finite everywhere. For every original value $z$ that occurs, $D_L(E_L(z))=z$ and $S_L(z)=E_L(z)$ as soon as $L>0$ exceeds the absolute values of all finite values that occur. This includes outputs as well as inputs. Hence the new gate gives the desired encoding on every assignment. The [unit cost][cost] for an arbitrary monotone function of two inputs matters here.

[The first section of Simulation.lean](Simulation.lean#L7-L161) checks the example on the pinned circuit type, the obstruction for any decoders satisfying the indicated bit identities, the choice $3,10$, global monotonicity and finite range of the clamping construction, its eventual agreement with the original encoding, and a separate global LP score recoder.

## A uniform score bound from Farkas' lemma

We also give a direct proof of the [earlier box construction][boxes] using the source's [two Farkas lemmas][farkas]. It avoids enumerating vertices of the boxes. The result is a little stronger than merely putting the new scores in the right order. At a lower assignment the new score is **at most the encoded old optimum**, including when that optimum was $-\infty$.

Fix one maximization gate $P$ with $k$ inputs and stored matrix of size $a\times b$. Fix any finite family of extended real input vectors $w_i$. Write $r_i=E_L(w_i)$ componentwise and $z_i=P.\mathrm{maximum}(w_i)$. The new LP on $r_i$ is

$$
\begin{aligned}
\max\quad &(c+C r_i)^\top p-Ks\\
\text{subject to}\quad &Ap\le b_0+B r_i+s\mathbf1,\qquad 0\le p\le H\mathbf1,\\
&-s\le L-1+(r_i)_j\quad(1\le j\le k),\qquad 0\le s\le J.
\end{aligned}
$$

Here $b_0$ is the original right-hand-side vector. Only nonnegative coefficients of $r_i$ occur in the right-hand sides and the objective. The upper boxes and the penalty use constants. The [formal matrix construction][matrices] places $s$ first and numbers the four groups of constraints with a finite equivalence.

For every sufficiently large $L$, the source [simultaneous witness lemma][beats] gives a point $p_i$ for each $i$ that has any strictly lower assignment. It is feasible in the original LP at $r_i$, every coordinate of $r_i$ is at least $1-L$, and its objective strictly exceeds $E_L(z_j)$ for **every** $j$ with $z_j<z_i$. This comes from choosing a finite witness to a strict supremum comparison, then increasing the clipped inputs enough to dominate the witness inputs. Use one nonnegative $H$ covering every coordinate of these finitely many points. Thus $(p_i,0)$ remains feasible and has the same score for any penalty. Choose a common nonnegative $J$ at least as large as every coordinate of $-(b_0+B r_i)$ and $1-L-(r_i)_j$. The point $(0,J)$ works at all assignments, including those with no witness requirement. Nonnegative bounds on empty collections can be zero.

Now fix an assignment with $z_i\ne+\infty$. Put $d=E_L(z_i)$, $u=b_0+B r_i$, $v=c+C r_i$ and $M=H\sum_j|v_j|$. We have $v^\top p\le M$ throughout the box. We prove $v^\top p-Ks\le d$ for all sufficiently large $K$ by three cases.

1. **Some input equals $-\infty$.** Its added constraint forces $s\ge1$.
2. **No such input and $Ap\le u,\ p\ge0$ is infeasible.** Farkas gives $q\ge0$ with $q^\top A\ge0$ and $q^\top u=-\delta<0$. Every point in the relaxed box satisfies $0\le q^\top Ap\le-\delta+s\sum_j q_j$, so $1\le s(\sum_j q_j)/\delta$.
3. **No such input and the original finite LP at $r_i$ is feasible.** Because $r_i\le w_i$, each such point witnesses a value in the [extended supremum][program]. Its objective is at most $z_i\le d$. The implication form of Farkas gives $q\ge0$ with $v^\top\le q^\top A$ and $q^\top u\le d$. Hence $v^\top p\le d+s\sum_j q_j$ for every relaxed point. Take $K\ge\sum_j q_j$.

In the first two cases write $1\le rs$ with $r=1$ or $r=(\sum_jq_j)/\delta$. Then $K\ge\max(M-d,0)r$ suffices. Finiteness of the assignment family gives a single positive price meeting all the bounds. The [Lean price proof][prices] uses these inequalities directly.

The [extended definition][program] at the finite vector $r_i$ also permits subordinate finite inputs. The same point is feasible at $r_i$ with at least its previous objective, since both input matrices and the optimizing variables are nonnegative. The bounds therefore [hold for the supremum itself][sup]. The fallback and the finite box give a finite score even when $z_i=+\infty$. If $z_j<z_i$, the new score at $j$ is at most $E_L(z_j)$ and the zero-slack witness at $i$ exceeds it. This proves [the single-gate lemma][apply] with no assumption about whether the original maximum is attained. Its quantifiers allow the replacement program to depend on the finite table and $L$.

## Gate costs and the full circuit

Let $a,b$ be the stored row and column counts of the original matrix, and $k$ the number of input wires. For a minimum the optimizing vector has dimension $a$. Use the [signed transpose][dual] before the box construction and transpose back afterwards.

| Gate | New stored rows | New stored columns | LP plus recoder size | Products in the slack expansion |
|---|---:|---:|---:|---:|
| maximum | $a+b+k+1$ | $b+1$ | $4+a+2b+2k$ | $2+a+2b+3k$ |
| minimum | $a+1$ | $a+b+k+1$ | $4+2a+b+2k$ | $2+2a+b+3k$ |

For the minimum the new value is $-Q.\mathrm{maximum}(-w)$ for the compact maximization $Q$. Its optimizing variables have the same feasible set as those of $Q$ at $-w$. Boundedness of the ordinary LP dual's feasible set is unnecessary. The sign changes occur in the matrix representation and the proof relating the scores. No decreasing gate is used.

For either kind of LP, recover the exact desired encoding by sending the same score to both ports of one real gate. On the first input take the maximum encoded target among observations whose score is at most that input, using a fixed finite lower bound if no score qualifies. This function is monotone everywhere. At an observed score it includes its own target and no strictly higher target can qualify. Thus even different scores for tied values give equal outputs. For a minimum the proof applies this rule directly to the scores after the signed transpose.

For an original circuit of $m$ gates and size $S$, [the theorem `all_wires`][all] tracks every original wire in the new circuit and keeps the last wire last. It proves at most $2m$ gates, size at most $4S$, and a bound of $3S$ on the table's product count at each LP. Every occurrence of a predecessor is redirected to the same translated wire. Nesting and reuse therefore cause no extra depth factor. The theorem [`finite_replacement`][all] transfers the original [strict separation predicate][cost] on the full finite Boolean cube. The Lean proof first takes the single-gate lemma as a premise of the [circuit induction][compile], then proves that lemma for every finite assignment family and discharges it. There is no LP premise in either final theorem. [The predicate `checked`][checked] requires the compact feasible sets at evaluated inputs and globally finite outputs for new real gates. [The theorem `checked_finite`][finite] also covers intermediate LP scores. The final [`comparison_table`][table] gives one implementation preserving every strict comparison between any two gates on any two assignments. Applying the equivalence in both directions also preserves ties.

To see why the [written slack identity][slack] fits the budget, for a compact maximum write $p_x$ for an optimal primal point at a row and $q_y$ for an optimal dual point at a column. They exist by finite linear programming duality on these nonempty bounded primal problems. Write $r_x=b_0+B w_x-Ap_x$, $r'_y=A^\top q_y-c-Cw_y$ and $F=w_y-w_x$ for the vector of predecessor slacks. In this paragraph the matrices and constants are those of the **new** LP. Its column value minus its row value is

$$
(r'_y)^\top p_x + q_y^\top r_x + (B^\top q_y+C^\top p_x)^\top F .
$$

Expand and cancel $q_y^\top A p_x$ to verify the equality. In the first two sums each product has a nonnegative row and column factor. In the last sum the two factors multiplying each slack are separately nonnegative and depend on only one side apiece. Hence the cost is one term per stored row, one per column and two per input. For a minimum interchange rows and columns and negate the values. This leaves each slack unchanged.

Each compact LP gives one conical node, each recoder or ordinary real gate one union node, and each input or constant one leaf. With $n$ denoting the number of edges, $2m\le 2S$ and $3S$ fit the [paper budget][paperbudget] when $S\le 2^n/4$ and the [Lean budget][leanbudget] when $S\le2^n$ and $n\ge2$. The slack expansion, its interpretation as node inferences and the application of the graph lower bound remain written arguments here. The upstream proof handles them independently.

## Reproduction

With absolute checkout paths and the upstream Lean 4.34.1 toolchain, run

~~~sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build LovaszSchrijver.Circuits.ToNodes
lake env sh "$AUDIT/audit-dec27/saturate176/replay.sh" "$SOURCE"
~~~

The [runner](replay.sh) checks the source pin and compiles [Simulation.lean](Simulation.lean) in a temporary directory against the supplied compiled dependencies. It treats warnings as errors, rejects proof placeholders and compares all 36 reports to the [recorded output](expected.log). The [isolated replay output](verified.log) matches that first log byte for byte. The final results use the original circuit definitions and discharge the intermediate LP premise.

[old]: https://github.com/Deicyde/crypto-notes-audit/blob/3b65c8ba68dbba3563df0ad76eaf7f62ab9a95c5/v1-audit/176/Review.md#L1-L3
[encoding]: https://github.com/Deicyde/crypto-notes-audit/blob/3b65c8ba68dbba3563df0ad76eaf7f62ab9a95c5/v1-audit/176/Review.md#L25-L29
[oldreal]: https://github.com/Deicyde/crypto-notes-audit/blob/3b65c8ba68dbba3563df0ad76eaf7f62ab9a95c5/v1-audit/176/Review.md#L45-L47
[score]: https://github.com/Deicyde/crypto-notes-audit/blob/3b65c8ba68dbba3563df0ad76eaf7f62ab9a95c5/v1-audit/176/Review.md#L45
[oldrecoder]: https://github.com/Deicyde/crypto-notes-audit/blob/3b65c8ba68dbba3563df0ad76eaf7f62ab9a95c5/v1-audit/176/Penalty.lean#L7-L72
[boxes]: https://github.com/Deicyde/crypto-notes-audit/blob/3b65c8ba68dbba3563df0ad76eaf7f62ab9a95c5/v1-audit/176/Review.md#L29-L43
[slack]: https://github.com/Deicyde/crypto-notes-audit/blob/3b65c8ba68dbba3563df0ad76eaf7f62ab9a95c5/v1-audit/176/Review.md#L49-L61
[claims]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Statements.lean#L63-L74
[sourceproof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/LowerBound.lean#L51-L91
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/circuits.tex#L5-L22
[gate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L38-L50
[clip]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Values.lean#L18-L39
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L54-L77
[program]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L14-L36
[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L54-L70
[paperbudget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/model.tex#L55-L73
[leanbudget]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/NodeTheorem.lean#L62-L66
[farkas]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Duality/Farkas.lean#L192-L207
[beats]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L39-L52
[matrices]: Simulation.lean#L445-L550
[prices]: Simulation.lean#L361-L442
[apply]: Simulation.lean#L583-L659
[all]: Simulation.lean#L688-L700
[finite]: Simulation.lean#L661-L686
[table]: Simulation.lean#L702-L716
[compile]: Simulation.lean#L216-L350
[checked]: Simulation.lean#L171-L200
[sup]: Simulation.lean#L552-L572
