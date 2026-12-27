# Note 195 · Which degree does the root divide?

**The extension can raise a row’s degree from zero to seven at level three and to fifteen at every higher level over the 64-element field.** Both examples use the correct finite product and meet the paper’s cutoff condition. The [introductory comment in Root.lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L5-L11) says the root “divides the degree along a line by `P`.” That description is accurate for the auxiliary one-variable operation. Reading it as a bound on the original function restricted to the line gives a false conclusion.

**Theorem 1.2 survives.** The [paper’s detailed explanation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L43-L55) includes the cost of expanding across the line. The [formal bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L66-L81) does too. This is finding 107. The ambiguity persists even after the choice of polynomial in [finding 62](../../findings-62-65/Shift.md) has been corrected.

[Finding 55](../../audit-dec27/ring195/README.md) concerns the [ring illustration](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L138-L147). The [main proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125) uses normal congruence subgroups and intersections with trace kernels. In the [actual upper-bound argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/FewSolutions.lean#L53-L71), conjugation preserves a trace-zero step in $K_j$ by normality of $K_j$. The [application](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L45-L61) takes $N=N_{n+2}\cap K_{j(n)}$, already normal in the ambient group. No inference from regularity of individual stages to regularity of their composite is needed. The root calculation below tests the positive lower bound.

## Direct calculation on the first noncommuting cover

Use the [paper’s parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L3-L12), so $h$ is a power of the characteristic, $q=h^2$ and $d=2h$. Take $m=3$, $P=q^k$ with $k\ge2$. At position $(a,b)$ write $A=a^h=[z]g_{12}$, $w=[z^2]g_{11}$ and $c=w-Ab$. The [coordinates](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L65-L116) range freely over $(a,b,w)\in\mathbb F_q^3$. On a row $b,w$ stay fixed. On a column $a,c$ stay fixed.

Write $\mathcal R_k(\varphi)$ for the [specified operation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L104-L115). Form $\varphi(gW_k(X,Y))$, throw away all terms divisible by $X^P$ or $Y^P$, then put $(X,Y)=(-a,-b)$. Higher factors of the infinite product are identity modulo this ideal. Set $X_i=X^{h q^i}$ and $Y_i=Y^{q^i}$. In the [descending finite product](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Series.lean#L69-L79), each upper step pairs with the lower steps at its own or a smaller index. Consequently the two coordinates of $gW_k$ reduce to

$$
A'=A+X_0,\qquad
w'=w+(A+X_0)Y_0+\sum_{i=1}^{k-1}(X_i-X_{i-1})Y_i .
$$

In fact the cross terms before reduction sum to $\sum_{i=0}^{k-1}(X_i-X_{i+1})(Y_0-Y_{i+1})$. For any power of $w'$ below $q$, the remaining $Y$-degree is at most $(q-1)q^{k-1}<P$. We may now substitute $Y=-b$. The sum telescopes to $w'=c-bX_{k-1}$. Since $X_{k-1}^h=X^P$, taking the $h$-th power leaves just $c^h$ modulo $X^P$. Thus for $0\le i,j<h$,

$$
\mathcal R_k(w^{i+h j})=w^i(c^h)^j=w^i(w^h-a b^h)^j.
$$

This identifies the output of the root on **every** reduced height monomial with the [explicit low-degree family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L23-L27). It also verifies surjectivity at this level independently of the shift argument. On the origin fiber these powers give a basis of all functions. Each output has row degree at most $j$ and column degree at most $i$.

Take $\varphi=w^{q-h}$ on the row $w=b=1$. The input is identically one. The output is $(1-a)^{h-1}$ of exact degree $h-1$, since $h-1<q$. In the binary example $D=56$, $Dh=448<4096=P$ and this degree is seven. This example uses an ordinary reduced polynomial and persists for every larger $k$.

## Can different valid choices change the output?

Yes. For $s\ge1$ let $\varphi_s=(A^{q^s}-A)w^{h-1}$. This polynomial gives zero at every matrix over $\mathbb F_q$, including every prescribed point. Both $k=s+1$ and $k=s+2$ satisfy $P>h(q^s+h-1)$. After the same transverse substitution the expression is

$$
(X_s-X_0)(c-bX_{k-1})^{h-1}.
$$

At $k=s+1$ the cutoff removes just the top term $b^{h-1}X^P$. The uncut expression vanishes at $X=-a$, so the answer is $a b^{h-1}$. At $k=s+2$ nothing reaches $X^P$ and the answer is zero. The zero polynomial also gives zero at either cutoff. Both outputs are valid solutions. The [uniqueness statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/idea.tex#L45-L49) fixes a regular function on the surface and a power $P$. Equality on finite-field points is weaker. The example uses the paper’s freedom of interpolation and does not claim Lean’s [particular interpolation proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Extension.lean#L73-L98) selects $\varphi_s$.

## A jump to degree fifteen at every binary level from four onward

In characteristic two let $m\ge4$. Take a polynomial $\psi$ prescribing the indicator of one point on the origin fiber. Use the [matrix representation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L20-L48) with $E_1=z e_{12}$ and replace $\psi$ by

$$
\Phi(g)=\psi\big(g(I-A(g)E_1)\big).
$$

This is a polynomial in matrix entries. It keeps the prescribed data since $A=0$ at the origin. A [row step](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Groups/Congruence.lean#L81-L93) adds $t^h$ to $A$ and multiplies $g$ on the right by $I+t^h E_1$. As $E_1^2=0$, $\Phi$ is constant on every row, even before restricting the parameter to the finite field.

Take $D=\deg\Phi$ and $k=4hD+1$. The earlier [strict degree estimate](../../grid-covers/Degree.md#2-a-digit-bound-rules-out-the-top-degree) bounds the root by $2h-1$ in both directions. The root still sums to one on the origin fiber. The [binary obstruction](../../fiber-sums/Fiber.md#all-binary-settings) has a useful asymmetry. Its column residues start at $2h$, whereas its nonconstant row residues start at $2h-1$. The [punctured-line sum argument](../../fiber-sums/Fiber.md#a-test-away-from-the-axes) therefore still forces fiber sum zero with **row cap $2h-2$ and column cap $2h-1$**. Each negative weight paired with a permitted exponent has nonzero residue modulo $q-1$ on its corresponding line. Hence some row of this root has degree exactly $2h-1$, which is fifteen for $h=8$. If the original constant on this row was zero, add one globally. The root also gains one, so the output degree stays the same.

## Why the proof works

[Lean replaces the product before shifting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Extension.lean#L58-L71). The transverse coefficient of order $j<P$ has along-line degree bounded by $D'+dj$ for a weight bound $D'<P$. This auxiliary degree is below $(d+1)P$. [Extracting multiples of $P$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions/Root.lean#L54-L71) then leaves degree at most $d$. The [restriction map](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/ManySolutions.lean#L76-L85) only needs a solution for every prescription. It needs neither uniqueness across choices nor degree division on the original row.

**Reproduction.** The [direct matrix calculation](bridge_root.py) uses formal polynomials modulo $(z^3,X^P,Y^P)$, reducing the three base coordinates as finite-field functions only after extraction. It compares all 145 basis images across the two fields at $k=2$ and tests both cutoff behaviors. The [weight check](bridge_weights.py) expands the binary certificate independently at six sizes. These are finite checks. The arguments for arbitrary parameters and levels are written deductions using the cited results. No upstream Lean rebuild was run.

```sh
python3 -B bridge_root.py | diff -u bridge_root.log -
python3 -B bridge_weights.py | diff -u bridge_weights.log -
```
