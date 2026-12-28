# Note 176 · Can finite values stand in for infinity inside the circuit?

**Yes, with a change to the gates.** Simply replacing the infinite input values of a linear program by large numbers can reverse a required comparison for *every* cutoff. The published proofs avoid this substitution. We give a second route to the circuit step of [Theorems 7.2 and 1.2][main]. On the Boolean cube, every circuit in the extended model has a representation of at most four times its size in which every linear program encountered has a nonempty bounded feasible set. All gate comparisons are preserved, including ties after recoding. The resulting proof fits the original node budgets.

## A strict reversal on two ordinary input bits

For bits $x,y$ use two maximization gates
$$
u=\max\{p:0\le p\le x-1\},\qquad
v=\sup\{yq:q\ge0\}.
$$
Their outputs feed $G(u,v)=\max\{p:0\le p\le1+u+2v\}$. All input coefficients are nonnegative, and both final coefficients are positive.

| Bits | $(u,v)$ | Actual $G$ | $G$ after replacing infinite inputs by $\pm L$, $L>1$ |
| --- | --- | ---: | ---: |
| 00 | $(-\infty,0)$ | $-\infty$ | $-\infty$ |
| 01 | $(-\infty,+\infty)$ | $-\infty$ | $1+L$ |
| 10 | $(0,0)$ | $1$ | $1$ |
| 11 | $(0,+\infty)$ | $+\infty$ | $1+2L$ |

The [paper][definition] and [Lean][maximum] take the supremum over finite input vectors below the given vector. On 01 **no such vector exists**. Thus $G$ [separates][separates] the projection $x$. The direct substitution places the negative input 01 strictly above the positive input 10. This checks the gate reduction. Both lower bounds survive.

[Clipping a gate's actual output][clip] preserves comparisons for sufficiently large $L$. Evaluating the unmodified gate on clipped predecessors is a different operation. The [paper][columns] treats a column with a negative infinite input separately. In [Lean][covers], lines 90–91 use that input itself to witness the exceptional column. Neither route replaces the entire circuit by the direct substitution.

## A finite replacement that preserves every comparison

Fix a circuit and the finite collection of assignments on which we need it. This can be the whole Boolean cube. Use one $L$ larger by more than one than all absolute finite gate values, increasing it as below. Encode $\pm\infty$ by $\pm L$ and leave the finite values on these assignments unchanged.

Consider a maximization gate with $k$ wires, $a$ constraints and $b$ variables. Let $z_i$ be its true output on assignment $i$ and $w_i$ the vector of encoded predecessors. For every $i$ with a strictly smaller output somewhere, pick a finite feasible witness whose objective beats all strictly smaller outputs. This exists by the supremum definition, even for $z_i=+\infty$. Take $L$ large enough for the clipped input to dominate the finite input of each witness. Feasibility and objective can only improve, since $B,C,p$ are nonnegative. Write $t_i$ for its resulting objective. Finitely many choices across all gates suffice. See also [the upstream witness lemma][beats].

With $\mathbf1$ denoting a vector of ones, change the program to
$$
\begin{aligned}
\max\quad &(c+Cw)^\top p-Ks\\
\text{subject to}\quad &Ap-s\mathbf1\le b_0+Bw,\quad 0\le p\le H\mathbf1,\\
&-s\le w_j+L-1\quad(1\le j\le k),\qquad 0\le s\le J .
\end{aligned}
$$
Here $b_0$ denotes the original right-hand-side constant. Choose $H$ large enough for all chosen witnesses, then $J$ so that $p=0,s=J$ always works on the finite domain. This is still an allowed program. The new input coefficients are nonnegative. The only negative objective coefficient added is constant.

* At the higher input $i$ in any strict comparison the witness works at $s=0$, so the new optimum is at least $t_i$.
* At a lower input $j$, a feasible point with $s=0$ excludes any predecessor equal to $-\infty$. The clipped input is then below the original one. Accordingly its objective is at most $z_j<t_i$. In particular, if $z_j=-\infty$ there is no such point.
* Each feasible polytope is nonempty and compact. For each vertex at the lower input with $s>0$, choose $K$ greater than its unpenalized objective minus $t_i$, divided by $s$. One positive $K$ suffices for all these finitely many vertices and comparisons. The vertices do not depend on $K$. The optimum is attained at a vertex, so it is strictly below $t_i$.

The new scores strictly respect the order between different original values. To restore ties and the exact encoding, use one [monotone real gate][gates] with the score fed to both ports. Return the greatest encoded target among scores at most the argument, with a default below all targets. The other port can be ignored. This operation is nondecreasing and finite everywhere.

For a minimum use the [signed transpose][transpose]. In detail, first represent the negative of the original minimum as a maximum on negated inputs. After the construction, replace the compact maximization $Q$ by the minimum for $Q^\mathrm{dual}$. Its value at $w$ is $-Q.\mathrm{maximum}(-w)$ with the same feasible region for the optimizing variables. Negate the argument and the result of the recoding **in its definition**. This gives a nondecreasing function and requires no negation gate. For each original real gate, decode inputs at or below $-L$ to $-\infty$ and at or above $L$ to $+\infty$, leaving interior inputs unchanged. Apply the old function and clamp **every output** to $[-L,L]$, including on unreachable pairs. This gives one globally monotone real gate. [The correction and Lean proof](../../audit-dec27/saturate176/README.md) show why changing only infinities can fail there. Inputs are unchanged and constants are encoded. This proves the claim by induction.

## Why the original node budget suffices

The compact program has $a'=a+b+k+1$ constraints and $b'=b+1$ variables. With the recoding gate its cost is $1+k+a'+b'+1\le4(1+k+a+b)$. We can account for nodes directly, avoiding a loss of four in the theorem.

For the new maximum choose optimal primal $p_x$ and dual $q_y$ on a row and column. Ordinary finite linear programming duality applies. With $r_x$ and $r'_y$ the respective nonnegative constraint slacks, and $F=w_y-w_x$, the column optimum minus the row optimum is

$$
(r'_y)^\top p_x + q_y^\top r_x + (B^\top q_y+C^\top p_x)^\top F .
$$

This follows by expanding and cancelling $q_y^\top A p_x$, using the new matrices. These are [permitted products][nodes]. The last term splits into two products per wire. Thus the compact gate costs one conical node with at most $a'+b'+2k\le3(1+k+a+b)$ summands. For a minimum exchange the rows and columns and negate values, preserving the slacks. Recoding is one union node. Inputs and constants give leaves, and ordinary real gates give union nodes.

A separating circuit of size $S$ therefore gives at most $2S$ nodes with at most $3S$ summands each. The [paper's row and column construction][rows] makes its final node fail everywhere. This contradicts the [paper budget][nodes] for $S\le 2^n/4$ and the [formal budget][formal] for $S\le2^n$ when $n\ge2$. The [numbered family][family] uses the same separation argument via [inclusion of the required equations][inclusion]. This rechecks the circuit reduction conditional on the node theorem and the graph construction. It does not reprove those inputs.

## Verification

[Clip.lean](Clip.lean) proves the finite evaluation, both infinite cases and the strict reversal for every $L>0$ against the upstream program definition ([output](Clip.log)). [Penalty.lean](Penalty.lean) checks the simultaneous witnesses, the implication for zero slack, the common price for a finite list, monotone recoding and the two size bounds ([output](Penalty.log)). The polytope argument, circuit induction and application to the node theorem are written proofs.

[boxes.py](boxes.py) separately computes the extended optimum by interval analysis and the bounded optimum by intersecting all pairs of boundary lines. It checks 432 one-variable programs on 25 input vectors each, with exact integer arithmetic for finite values. The new programs preserve all 74,817 strict comparisons. Direct substitution loses 19,365 at $L=16$ ([output](boxes.log)). These counts test the transformation. The published proof handles the exceptional columns separately.

Run with Python 3.10+ and Lean 4.34.1 with the pinned project's compiled dependencies, including the upstream ToNodes module, on LEAN_PATH. This replay uses existing compiled dependencies.

~~~sh
for f in Clip Penalty
do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true "$f.lean"
done
python3 -I -B boxes.py
~~~

[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/circuits.tex#L7-L16
[maximum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L14-L36
[separates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L74-L77
[gates]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L38-L63
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Statements.lean#L63-L74
[clip]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/Values.lean#L18-L39
[columns]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/circuits.tex#L27-L45
[covers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L75-L97
[beats]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L39-L52
[transpose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/ToNodes.lean#L54-L70
[nodes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/model.tex#L55-L73
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/circuits.tex#L18-L27
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/NodeTheorem.lean#L62-L66
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L109-L137
[inclusion]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/LowerBound.lean#L51-L91
