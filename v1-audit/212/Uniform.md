# Note 212 · Can the proof subtract two independently optimized dimensions?

**Two legal tuples can give incompatible minima in every dimension from eight onward. The proof supplies a common witness.** The [induction][ind] behind [Theorems 1.1 and 1.2][main] needs a single tuple that nearly minimizes two different quantities. We tested that step where the predicted coefficient is strictly positive. We also checked whether the [weaker formal version][diff] of Lemma 8.5 loses the paper's simultaneous guarantee.

## The subtraction test

In degree two, let $a,b$ denote the dimensions left in degrees one and two **before** adding a last linear form, and $c$ the dimension in degree two **after**. Multiplication by that form gives $b\le a+c$. Minimizing each number over the same pair of tuples can break this inequality.

| Eight variables | $a$ | $b$ | $c$ |
| --- | ---: | ---: | ---: |
| Tuple A | 8 | 22 | 14 |
| Tuple B | 6 | 21 | 21 |
| Minimum over the two endpoints | 6 | 21 | 14 |
| Any other point of the line | 6 | 7 | 1 |

The third row would require $21\le20$. The fourth row achieves the actual series coefficients simultaneously. Here is the construction over the rationals. We use [size-one matrices][def], so commutation is automatic.

For any $n\ge8$, call the last four variables $u,v_1,v_2,v_3$ and set $b_j=v_j-u-x_j$. Use two linear forms, then $2n-2$ squares, then one last linear form.

* A starts with two zeros. Square all $n$ variables and the sums $x_p+x_q$ for $n-2$ distinct unordered pairs among the first $n-4$ variables. Finish with $b_1+b_2+b_3$.
* B starts with $b_1,b_2$. Use zero for every square and finish with $b_1$ again.

Put $t=\binom{n-1}{2}$. The triples are $(n,t+1,t+1-n)$ and $(n-2,t,t)$. For A the squares remove the diagonal monomials and the selected pairs. Multiplication by the last form is injective from degree one. Indeed, all six products between the last four variables survive. Dividing the coefficients of a putative kernel vector on those four variables by the corresponding nonzero coefficients of the last form, any two ratios must sum to zero. All four vanish. The products with $u$ then force all remaining coefficients to vanish. B just eliminates two variables. Thus the error in taking the three endpoint minima is always one.

Mix the **roots** by $(1-s)A+sB$. For every $s\ne0,1$, the first two forms eliminate $v_1,v_2$ and the last also eliminates $v_3$. Each eliminated square becomes $(u+x_j)^2$, supplying the new monomial $ux_j$ after removing the diagonal terms. All $2n-2$ squares stay independent before and after the last relation. The resulting triple is

$$
\left(n-2,\ t-(2n-2),\ \binom{n-2}{2}-(2n-2)\right).
$$

**Independent lower bound.** These are global minima even allowing matrices of arbitrary size $r$. Work over the rational function field in $t'$ and perturb the $k=2$ or $3$ linear matrices to $D_i=Y_i+t'x_i I_r$. They still commute. The minor on the rows for the first $k$ variables has leading term $(t')^{kr}$. Thus the $kr$ columns are independent in degree one and $(n-k)r$ dimensions remain. In degree two the $knr$ multiples have at least $\binom{k}{2}r$ independent relations. For each pair $i<j$ put $D_jv$ in slot $i$ and $-D_iv$ in slot $j$, with $v$ ranging over the constant basis. Commutation makes these relations and independence of the columns proves their independence one slot at a time. Each square removes at most $r$ more dimensions. After division by $r$ this leaves at least
$\binom{n+1}{2}-kn+\binom{k}{2}-(2n-2)$.
Specializing $t'$ to zero can only decrease the ranks of the relation matrices. This proves both degree-two bounds without relying on the theorem under review.

## Why the general proof works

For any $\epsilon>0$, [the mixing argument][mix] finds one module with $a$ and $c$ simultaneously within $\epsilon$ of their normalized infima. Its $b$ is at least the normalized infimum of $b$. Hence $\inf b\le\inf a+\inf c+2\epsilon$. Letting $\epsilon$ go to zero gives the [actual step][subtract]. Neither infimum needs to be attained.

There is a direct check for all degrees. Work with the [matrix description of the infimum][glb]. If the omitted power has degree $d_i$, now take $a,b,c$ in degrees $D-d_i,D,D$ respectively, with $D\ge d_i$. Extend any tuple missing index $i$ by a zero matrix. Given tuples $Y,Z$ approaching the desired $a,c$ separately, the matrices
$(1-s)Y_j\otimes I+sI\otimes Z_j$
commute. At zero and one they give copies of the two tuples, preserving normalized dimensions. Each rank witnessed by a nonzero minor at one endpoint is attained or exceeded except at finitely many $s$, since multiplication matrices in these degrees depend polynomially on $s$. The field is infinite, so both tests can be met together. This bypasses the full defect comparison for the subtraction step.

The [paper's Lemma 8.5][family] asserts an exact comparison outside one finite exceptional set, for **all** growth factors $\mu\ge0$. The [formal lemma][formal] fixes the test maps and one $\mu$ and allows positive error. Here is how to recover the full comparison.

1. In the paper's [finite-dimensional graded pieces][finite], take $V=Z_b^*$ and $W=Z_a^*$, now using $a<b$ for the two **degrees** of the lemma. In $V$ the dual of the quotient by the prescribed powers is $\ker A_s$, where $A_s$ stacks the transposes of the maps multiplying by those powers into degree $b$. Write $L_j(s):V\to W$ for the transposes of multiplication by the active degree-$(b-a)$ monomials of the test algebra. All these maps are polynomial in $s$.
2. For $P\subseteq\ker A_s$ put $R=\sum_j L_j(s)P$. The [defect][delta] is the maximum of $\dim P-\mu\dim R$. Indeed $P^\perp$ and $R^\perp$ give the allowed kernels in the two degrees. The latter contains the lower relations because multiplication preserves the ideal of powers. It is the largest possible lower kernel for that $P$.
3. To hold the tests fixed, replace $V$ by $T=V\oplus W^k$, with $k$ monomials. Use a [single power of exponent one][kernel] to impose
   $A_sv=0$ and $w_j=L_j(s)v$.
   This uses one polynomial endomorphism sending $(v,w)$ to $(A_sv,w-L(s)v)$ in a fresh summand. The [fixed tests][images] project each $w_j$ into **one common copy** of $W$. Extend all maps by zero off $T$. Projection onto $v$ identifies the graph subspaces with the original subspaces and preserves both dimensions. The formal lemma requires no freeness of this auxiliary space.
4. Only finitely many dimension pairs are possible. For every pair exceeding the baseline bound at some $\mu$, choose one such $\mu$ and half that positive gap as the allowed error. The formal lemma excludes that pair except at finitely many parameters. Taking the finite union excludes every violation at once. [Uniform.lean](Uniform.lean) verifies this step directly against the upstream lemma.

This also gives the paper's comparison for moving test maps. The general proof uses only finite simultaneous approximation. It does not claim exact attainment of every infimum.

## Checks

[The rank calculation](pencil.py) uses rational elimination on the full relation spaces for seven choices of $n$, with both endpoints and five other parameter values each. See [pencil.log](pencil.log). [The Lean replay](replay.py) reads 18 pinned modules from Git, combines their bodies in dependency order under one Mathlib import and checks the audit lemma. The graph construction and the general family calculation are written arguments. The [axiom log](Uniform.log) lists only the three standard axioms. We did not rebuild the entire project.

~~~sh
python3 -B pencil.py | diff -u pencil.log -
# With the pinned Mathlib dependencies on LEAN_PATH
python3 -B replay.py /path/to/crypto-notes | diff -u Uniform.log -
~~~

[ind]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Induction.lean#L31-L49
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/MainTheorems.lean#L18-L43
[diff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/README.md#L43-L49
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Definitions.lean#L75-L93
[subtract]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/GrowthOfQuotients/Minimizing.lean#L86-L100
[mix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/GrowthOfQuotients/Minimizing.lean#L36-L71
[family]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/growth.tex#L91-L117
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/GrowthOfQuotients/Semicontinuity.lean#L71-L84
[finite]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/prelim.tex#L3
[delta]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/growth.tex#L18-L22
[kernel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Dual/Subspaces.lean#L42-L48
[images]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Dual/Images.lean#L43-L54
[glb]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Duality.lean#L124-L131
