# Note 220 · How much error can the second sample hide?

**The factor 92 is valid. The exact factor for the hypotheses of [the Lean lemma][helper] is 84.** Both samples include a version of $b$. The published calculation only uses the marginal estimates for the second version of $a$. If we keep only those second-sample estimates, 92 is sharp. Using the estimates for both copies saves eight units of error.

This checks the final comparison in [Theorem 1.1][main]. The conclusion holds. The result below concerns abstract entropy tables satisfying the stated inequalities. The sharp examples are **not asserted to be quantum states**. The [earlier factor 52](../../note-220/Entropy.md#1-combine-the-last-two-terms-before-replacing-systems) uses more information from an earlier stage of the construction.

## The inputs

Write $h$ for the target table on $a,b,c,d$, with $h(\varnothing)=0$. Let $S$ satisfy [the basic inequalities][basic] on eight systems, including copies $e=a'$ and $f=b'$. The other two primed systems do not enter the comparison. The [second-sample conditions][sample] with error $u$ are as follows.

* For each of the [twelve listed sets][list], $S$ is within $u$ of $h$.
* On replacing all occurrences of $a,b$ in such a set by $e,f$, the allowance is $(1+4j)u$, where $j$ is the number of labels from $c,d$ in the set.
* $D=S(ab\mid cdef)\ge h(abcd)-h(cd)-10u$.

The set $cd$ is absent from the list. The last condition supplies the necessary information about $h(cd)$.

## Two ways to use the same five-system inequality

Let $P(a,b,c,d,e)$ be the [sum of ten nonnegative conditional mutual informations][five], with the arguments in the indicated order. All entropies and mutual informations below use $S$. The [paper][paper] effectively uses $P(a,b,c,d,e)+3I(ab;f\mid cde)$, so the last conditional term becomes $-3D$. Its first-sample terms cost $14u$. Its second-sample terms $2S(ec)+2S(ed)-S(e)-3S(ecd)$ cost $(10+10+1+27)u$. The conditional costs $30u$, giving $92u$.

Instead take $P(e,f,c,d,a)+3I(b;ef\mid acd)$. This is nonnegative and expands to

$$
\begin{aligned}
&2S(ac)+2S(ad)-S(a)-2S(c)-2S(d)-3S(acd)+3S(abcd)\\
&+S(ec)+S(ed)+S(fc)+S(fd)-S(ef)-S(ecd)-S(fcd)-3D .
\end{aligned}
$$

This uses the same direction of the independence estimate as the paper. The added term is exactly $3[S(b\mid acd)-S(b\mid acdef)]$. It changes $-3S(acdef)$ into $3S(abcd)-3S(acd)-3S(abcdef)$.

The first line costs $15u$. The second line before $-3D$ costs $(4\cdot5+1+2\cdot9)u=39u$. Substituting the lower bound for $D$ costs another $30u$. The target terms give precisely $\mathrm{ZY}(h)$, so

$$
0\le\mathrm{ZY}(h)+84u.
$$

For the [actual construction][actual], every $u>388\epsilon$ is available, with $\epsilon$ an upper bound for the directed conditional entropies. Taking the scalar limit gives $84\cdot388=32{,}592$ times the largest directed term. [The penalty dominates that term][penalty]. The paper allows $10^5$ times the penalty and uses $708$ in place of $388$. Both budgets suffice.

## Exactly how close can the separating table get?

Take the paper's [Vámos table][vamos] $V$ and let $H$ be one bit shared by $b,d$ alone. Thus $H(W)=1$ when $W$ meets $\{b,d\}$ and zero otherwise. For $h=tV+rH$, $t,r\ge0$, the least error compatible with **all** the above conditions on $S$ is

$$
u_{\min}=\max\left\{\frac{t}{84},\frac{2t-r}{167}\right\}.
$$

In particular $V$ itself needs error at least $2/167$, and adding just one shared bit to $84V$ gives an example attaining the general factor 84.

For the lower bound, $\mathrm{ZY}(h)=-t$. Repeat the new proof interchanging $a,b$ and $e,f$. Add the two nonnegative expressions and $I(a;b)$. The two terms $-S(a)-S(b)$ become $-S(ab)$, saving one unit of error. The total cost is now $(29+78+60)u=167u$. The target expression is $\mathrm{ZY}(h)+\mathrm{ZY}_{a\leftrightarrow b}(h)+I_h(a;b)=-2t+r$, which proves the other lower bound.

For attainability, [the exact tables](budget.py) give the following certificates. Each target and each sample is monotone and submodular with value zero at the empty set. These properties imply both basic inequalities.

| Sample | Target | Error | Conditions checked |
|---|---|---:|---|
| `S92` | $92V$ | 1 | All first estimates, the second estimates involving $e$ alone as a primed label, and the conditional bound |
| `S84` | $84V+H$ | 1 | All |
| `S167` | $167V$ | 2 | All |
| `B` | $H$ | 0 | All, by sharing the bit with $b,d,f$ |

The first sample in this table fails the second estimates for $f,ef,fc,fd,fcd$. It explains exactly why omitting information about $f$ costs something. For $r\le t/84$ combine $r$ times `S84` with $(t-84r)/167$ times `S167`. For $r\ge t/84$ combine $t/84$ times `S84` with $(r-t/84)$ times `B`. These nonnegative combinations preserve all the conditions and give the displayed minimum.

Run `python3 -I -B budget.py` to reproduce the [log](budget.log). The script checks the linear identities on every coordinate, tests all subset pairs for monotonicity and submodularity after extending samples to eight systems, and verifies the three required estimates in integers. A numerical linear program helped locate the certificates. No numerical optimization is needed to verify them. This establishes sharpness only for the final comparison using these inputs. It leaves open the best coefficient for quantum states.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L28-L34
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L96-L106
[helper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L30-L47
[list]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L14-L28
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L19-L26
[basic]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L30-L50
[five]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Tables.lean#L75-L99
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L53-L68
[penalty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L27-L45
[vamos]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L49-L77
