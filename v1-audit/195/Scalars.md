# Note 195 · Does changing fields preserve the solution space?

**Theorem 1.2 survives the change of scalars.** The dimension is multiplied by six on every finite normal quotient in the construction. But after extending back to the original field, the solutions need not be six copies of the original solutions with the same sheet translations. On the first 64-sheet congruence cover, the two kernels have dimension 74,934 each. Requiring the unknowns to be affine functions of the sheet label leaves **3,252 dimensions** for the actual matrix and **3,420** for six copies. This distinction occurs at every prime.

## What the proof needs

The [paper][paper] and [formal theorem][formal] fix one matrix before choosing the chains or the tolerance. For each prime $p$, [the construction][setting] uses $F=\mathbb F_{p^6}$, $h=p^3$, $q=h^2$ and $d=2h$. Writing each coefficient as its six-by-six multiplication matrix in a fixed prime-field basis gives a [coordinate bijection on full kernels][coords] over $\mathbb F_p$. The dimension over that field is six times the original $F$-dimension. [Extension to any field of characteristic $p$][extend] preserves finite matrix rank by the nonzero-minor test. No embedding of $F$ into the target field is necessary.

The [index denominator][norm] is unchanged by the group isomorphism. Thus all three limits also scale by six. For a requested $\varepsilon>0$ the proof [chooses the small limit below $\varepsilon/6$][scale] before scaling. The same prime-field matrix, group identification and chains for a given tolerance work for every target field of that characteristic. [Lean quantifies over the field universe][main]. This argument uses complete spaces of functions on finite quotients.

## A test on the actual congruence chain

Write $Q=H/N_3$. The [height formulas][height] identify $Q$ with the additive group of $F$. Traversing [the rectangle][rectangle] $\gamma_{ab}$ shifts the sheet label $t$ by $\delta=a^h b$. In the [matrix equation][matrix] a column value at $t$ equals a row value at $t+\delta$. Test only unknowns in $V_1=\{c+et:c,e\in F\}$. They embed by pullback in all later congruence quotients.

This restriction detects a difference intrinsic to the kernels as representations of the fixed group $Q$. For each linear functional $\lambda(f)=\sum_z c_z f(z)$ vanishing on $V_1$, form the operator $f(t)\mapsto\sum_z c_z f(t+z)$. It kills $V_1$ by translation invariance. Conversely, testing all these operators at $t=0$ forces $f\in V_1$. Thus the subspace of solutions under test is the common kernel of operators built from the translations. Every $F$-linear isomorphism commuting with all sheet translations would preserve its dimension.

Extend the prime-field matrix back to $F$. Simultaneous diagonalization of its multiplication blocks gives six matrices, with coefficients raised to $p^j$ for $0\le j<6$ and group elements unchanged. Indeed the six embeddings of $F$ over its prime field give independent eigenfunctionals, since a nonzero linear combination of the powers $X^{p^j}$ has degree below $q$ and cannot vanish on $F$.

In component $j$ apply inverse Frobenius to the **coefficients** of the affine sheet functions, keeping the formal variable $t$ fixed. This restores the ordinary line polynomials. The shift becomes $a^u b^v$ with $u=p^{(3-j)\bmod 6}$ and $v=p^{(-j)\bmod 6}$. Put $D=d+1$.

* The slopes must agree at every crossing, hence give one polynomial $P(a,b)$ of degree below $D$ in each variable.
* The intercepts must differ by $a^u b^vP$. This is a sum of a function of degree below $D$ in $a$ and one of degree below $D$ in $b$ exactly when it has no terms of degree at least $D$ in both. This follows by sorting the unique polynomial representative of degree below $q$ per variable. Each admissible difference leaves $D^2$ free intercept parameters.
* Since $d+p^5<q$, no exponent wraps. Exactly $\min(u,D)\min(v,D)$ coefficients of $P$ are disallowed. The component nullity is $2D^2-\min(u,D)\min(v,D)$.

The losses at $j=0,3$ equal $h$. All four others exceed $h$ since one exponent exceeds $h$ and $D>h$. For $p=2$ the losses are $8,68,32,8,68,32$. Six identical copies would lose only $6\cdot8$. The difference is 168.

## Independent checks

[The calculation](scale_check.py) first uses the binary multiplication blocks directly, without splitting. To extract a high coefficient of degree $r$ in one variable, sum values multiplied by the matrix of $x^{63-r}$ over all $x\in F$. Power sums give the coefficient for $17\le r\le63$. The shift acts by ordinary field scalars on the sheet variable. Elimination gives compatibility ranks 8 and 216.

The second check allows every sheet degree cutoff from 0 through 63. In each component it expands $a^i b^l(t+a^u b^v)^k$ for $i\le16$, $l\le63$ and $k$ up to the cutoff. The result must have degree at most 16 in $b$ to define the matching columns. Elimination on the forbidden terms splits by $(i+uk,l+vk)$ modulo 63, retaining distinct exponents 0 and 63. [The log](scale_check.log) shows equality with six copies only at cutoffs 0, 62 and 63. Degree at most 62 is the zero-sum condition on the sheets. At 63 the check recovers the [previous full count](../../findings-62-65/Shift.md) of 12,489 per component.

Run `python3 -I -B scale_check.py | diff -u scale_check.log -`. These are finite calculations and a written argument. The restricted counts do not affect the full nullity or refute any stated limit.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/intro.tex#L19-L23
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L22-L31
[setting]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L84-L91
[coords]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Scalars.lean#L52-L84
[extend]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Nullity/Scalars.lean#L28-L48
[norm]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L21-L32
[scale]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Theorem.lean#L112-L142
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Main.lean#L11-L32
[height]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Example/Surface.lean#L65-L106
[rectangle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Construction.lean#L72-L86
[matrix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L25-L35
