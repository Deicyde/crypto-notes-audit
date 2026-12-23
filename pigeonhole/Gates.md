# Note 170 · Which parts of a pigeonhole proof must be large?

The earlier audit found that [Lean's rule constant](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/SmallRank/Lines.lean#L15-L18) grows when a rule is copied. The proof system itself stays the same. Here is a stronger conclusion about what is essential in the [main lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/intro.tex#L13-L17). This is a written extension of the paper’s rank proof. It makes no claim of priority.

**Count just the distinct binary AND and OR subformulas anywhere in a refutation.** Identical subformulas count once, even across lines. Charge nothing for the number of lines, variables, negations, MOD gates, or inputs to MOD gates. Keep the [syntax, substitution and semantic soundness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L14-L64) and the [rules for hypotheses, inference and reaching false](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L79-L126). We can even allow an infinite supply of sound rule schemas, under the restrictions below. This enlarged class is a mathematical model. No efficiency of recognizing its rules is assumed.

Let $h$ be this count in the proof. Require at most $b$ distinct AND and OR subformulas across the premises and conclusion of each **schema before substitution**. Take $b\ge6$ to cover the [MOD step axioms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/prelim.tex#L15-L22), with a separate input variable for every argument, including the last. Write $d$ for the paper’s full depth and $e$ for depth with MOD levels free. Both count unbroken runs of identical ANDs or ORs as one level. A MOD still breaks such a run.

| Modulus | Premise limit per rule | Depth held fixed |
|---|---|---|
| $p=2$ | None beyond finiteness | $e$ only |
| Odd prime $p$ | At most $\ell$ | $d$ and $e$ |

For fixed $p,b$ and the indicated bounds, every refutation of either [pigeonhole formula on $n+1$ pigeons and $n$ holes](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/prelim.tex#L35-L43) satisfies

$$
h \ge 2^{\Omega(n^{\epsilon/(e+1)})},\qquad \epsilon=\frac1{6\log_2(p+2)}.
$$

For odd $p$ dropping the premise limit admits a depth-two polynomial refutation in the enlarged model, even with at most **one** AND or OR per ordinary schema. The last section constructs it. Neither direction contradicts the original finite-system theorem.

## A smaller list of errors

Use the [paper’s filtered spaces and interpretation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L5-L23), with degree $c$ and $v$ formula variables from the CNF. Set extra variables to zero. Fix integers $k\ge0$, $t\ge1$, and put

$$
T=1+v+h,\quad P=(p-1)^d,\quad \Delta=c(p-1)^{d+1}t^{e+1}.
$$

Follow [Step 1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L91-L112) once per syntactically distinct subformula. A formula with depths $i,j$ receives a Boolean approximation of degree at most $c(p-1)^i t^j$. Indeed a MOD costs a factor of $p-1$, negation costs nothing and a flattened AND or OR costs $(p-1)t$ by the [gate lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L57-L73).

Each flattened gate has at most $h+1$ distinct operands. Identify identical subformulas in its tree of like connectives. The resulting $r$ distinct internal nodes have $2r$ child slots. At least $r-1$ slots point to other internal nodes. This leaves at most $r+1$ different boundary formulas. Thus all formula approximations together use at most $h(h+1)$ error products.

For each line write $a_i=1-\widehat{\phi_i}$ for its approximate falsity indicator. These functions span a space of dimension at most $T^P$. Treat the approximations of all ordinary binary gates as new atoms alongside the input variables. In these atoms negation is affine and MOD is a polynomial of degree at most $p-1$. Thus every $a_i$ is a polynomial of degree at most $P$ in the atoms. Padding monomials by ones gives at most $T^P$ ordered products.

Scan up to the first constant false. Retain $a_i$ whenever it is independent of previously retained functions, giving a list $u_1,\ldots,u_L$ with $L\le T^P$. This is only a choice of basis. All original inferences remain available. Approximate the NOR of each retained prefix by $Z_j$ as in Step 1, with $Z_0=1$. These gates contribute at most $L(L+1)/2$ further error products. Multiplying any earlier falsity indicator by $Z_{j-1}$ at the step retaining $u_j$ gives a linear combination of already budgeted products. Also $Z_L=Z_L\cdot1$ is such a combination, since the false line ensures $1$ lies in the final span.

## One inference with large schemas

Use $J_r=I_{r\Delta}+\sum_f B_{r\Delta}f$ for the errors just counted. It satisfies $B_{s\Delta}J_r\subseteq J_{r+s}$. By [Step 2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L114-L128), for each binary gate the output approximation minus its truth-table value on the approximated immediate inputs is a discrepancy $q\in J_2\cap B_{2\Delta}$. We show

$$
a_i\in J_R+\sum_{j<i}B_{R\Delta}a_j.
$$

[Clause lines](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L130-L138) already give $a_i\in J_2$. The MOD axioms are sound schemas with the full MOD input list left in the schema. For a rule instance use only the discrepancies for gates of that schema, evaluated after substitution.

**Any prime, bounded premises.** Take $R=1+\ell+4b$. A squared discrepancy is a Boolean indicator, since the discrepancy is $0,1$ or $-1$. Where all discrepancies and premise falsities vanish, soundness forces the conclusion. Thus pointwise

$$
a_i=a_i\left[1-\prod_{j\text{ premise}}(1-a_j)\prod_{q\text{ discrepancy}}(1-q^2)\right].
$$

Telescope the bracket one factor at a time. Each premise costs one unit of degree, each squared discrepancy belongs to $J_4\cap B_{4\Delta}$, and $a_i$ costs one. This proves the inclusion.

**Parity, any number of premises.** Take $R=b+3$. Introduce formal Boolean coordinates for all schema variables and for the outputs of its distinct ordinary gates. With those outputs treated as inputs, every remaining expression is affine over $\mathbf F_2$, including any nested parity gates. Fix a bit $\beta_g$ for the left input $x_g$ of each ordinary gate. Consider these affine equations in the formal coordinates.

- Every premise falsity vanishes and $1-a_i$ vanishes.
- Each $x_g=\beta_g$ and each output equals the gate applied to $\beta_g$ and its right input.

This system is inconsistent by soundness. Thus a linear combination of its residuals is 1, by eliminating the variables. Evaluate it on the actual approximations and multiply by $a_i$ times the indicator of this branch. The indicator has degree at most $b\Delta$ as a product of input bits or complements. The $1-a_i$ and branch-fixing terms vanish. Each gate residual now agrees with its discrepancy on the branch, so its weighted term lies in $J_{b+3}$. Sum over the branches to obtain the inclusion. No factor depends on the number of premises.

## Back to the board

Multiply the inclusion for the line retained as $u_j$ by $Z_{j-1}$. The earlier-line products are linear combinations of errors, hence $Z_{j-1}u_j\in J_{R+1}$. The [same telescoping identity and kernel argument as Steps 4–5](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/rank.tex#L141-L156) work on these prefixes. Specifically, expand

$$
Z_{j-1}-Z_j=Z_{j-1}(1-Z_j)-Z_j(1-Z_{j-1})
$$

by the gate lemma. Each multiplier costs at most one additional unit, giving $1\in J_{R+2}$ after summing and adding $Z_L$. For $D\ge(R+6)\Delta$ the rank bound becomes

$$
p^t\rho(k,k+D)\le\left[h(h+1)+L(L+1)/2\right]\dim Q_{k+2\Delta}
\le 2T^{2P}\dim Q_{k+2\Delta}.
$$

Use the [board rank theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/matchings.tex#L17-L23) with surplus $p^s$, $s$ largest with $(7(p+2)^s)^6\le n$, $D=2^s-1$, and the [degree-one pigeonhole interpretation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/bounds.tex#L30-L36). Whenever $(R+6)\Delta<2^s$ we get $T^{2P}\ge p^t/(4n)$. Now $2^s=\Theta(n^\epsilon)$, so choose $t$ a sufficiently small constant times $n^{\epsilon/(e+1)}$, rounded down. Under the stated bounds $P$ is constant, even for unbounded parity depth. Subtracting $1+v=1+n(n+1)$ gives the claimed estimate. The same calculation allows $R=O(n^\eta)$ for $0\le\eta<\epsilon$, replacing $\epsilon$ in the exponent by $\epsilon-\eta$.

## Why odd primes need a restriction on premises

For $p\ge3$, the following three formulas together express $z=x\vee y$.

$$
\neg\mathrm{MOD}_{p,0}(z,\neg x),\qquad
\neg\mathrm{MOD}_{p,0}(z,\neg y),\qquad
\neg\mathrm{MOD}_{p,0}(x,y,\neg z).
$$

The first two force $z$ whenever either input is true. The third excludes $z=1$ with both inputs false. In each correct row all three counts are 1 or 2. Substituting $x\vee y$ for $z$ gives three sound axiom schemas with one OR each.

Choose binary trees for the ordinary pigeonhole clauses. Use one final rule schema with fresh variables $z$ for the internal nodes and the original literals at the leaves. Its premises are the three formulas above for every node, plus the root variables. Its conclusion is false. This schema has **zero** ordinary gates and is sound, since any assignment satisfying the premises would satisfy the pigeonhole CNF. Instantiate each node variable by its actual disjunction. The required premises are precisely instances of the three axioms and the original clauses. All lines have depth at most two and polynomial symbol count in total. One final schema per input size gives a single infinite family. The same proof works for functional pigeonhole by ignoring the extra clauses. Compare the paper’s [observation about unrestricted two-premise rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/limits.tex#L7-L10), where the issue is unrestricted schema size.

## Checks

[Affine.lean](Affine.lean) checks the affine elimination and weighted branch argument for arbitrary finite families in the paper’s filtered spaces. It takes the affine representation and semantic implication as hypotheses. [Span.lean](Span.lean) checks the dimension estimate for linearly independent falsity indicators on the upstream formula type, assuming the stated exact operations and a finite set containing 1 and the nonzero atom values. The translation to affine residuals, choice of prefixes, rank argument and asymptotics are written proofs. [gates.py](gates.py) tests the basis calculation and builds the odd-prime derivations, with [exact output](gates.log). Run [replay.sh](replay.sh) in the [same Lean environment](Locality.md#verification).

For the [separate dimension check](span.log), use the same `HERE` and run these commands from the pinned Note 17 directory.

```sh
lake build FregeModP.Background.Formulas
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$HERE" "$HERE/Span.lean"
```
