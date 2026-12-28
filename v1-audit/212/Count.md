# Note 212 · Is there a missing dimension when the number of variables equals dm?

**The dimension count in Proposition 7.2 is exact.** The paper bounds the new quotient using evaluations at $n+1$ points. Lean uses those points and $dm+e-n-1$ more in degree $e>0$. At the boundary $n=dm$, degree one needs no extra point. In every higher degree each extra point accounts for one whole copy of the old quotient. The calculation below gives equality for the [actual expansion][construct] in the proof of [Theorem 1.3][statement].

## Reversing the map in the proof

Put $N=dm$ with $d,m\ge1$. Work over the [infinite field used in the proof][field]. After adding the variable, write $B=R_{n+1}^r$ and $C=B/\sum_i A_i B$. Let $D$ be the cokernel after [adding the matrix][paper], of size $Nr$. The following identity holds for $e\ge1$ with $N+e\ge n+1$.

$$
\dim D_e=\sum_{j=1}^{n+1}\dim(C/x_jC)_e+(N+e-n-1)\dim C_e.
$$

To prove it, take distinct marked points $p_j$ and write $\pi_U=\prod_{j\in U}(t-p_j)$. Denote polynomials of degree below $s$ by $P_{<s}$. A functional on the new free module in degree $e$ is a linear map $\varphi:B_e\to P_{<N}$. Write $A_i=\sum_T x_T A_{i,T}$ as in the paper. The functional kills the new images exactly when, for all $i$ and $b\in B_{e-d}$,

$$
\sum_T \pi_T\varphi(x_T A_{i,T} b)=0.
$$

The [paper][dual] gives the forward implication. For the converse, let $w_\ell\in P_{<N}$ be the restriction of the functional to the $\ell$-th new matrix applied to $b$ tensored with the auxiliary dual space. By the transposed construction the left side is $w_0+q_i w_i$. If these all vanish, $w_0$ is divisible by all the pairwise coprime $q_i$. Their product has degree $N$, so $w_0=0$ and then every $w_i=0$. This is exactly [the degree-one injectivity Lean uses][free]. When $e<d$ there are no images to test.

Now set $\psi(x_U v)=\pi_U\varphi(x_U v)$ for a squarefree monomial of degree $e$ and a constant vector $v$. On an input $b=x_V v$ the equation above, multiplied by $\pi_V$, says $\psi(A_i b)=0$. Terms with $T\cap V\ne\varnothing$ vanish on both sides. Thus $\psi$ descends to $C_e$ and its value at $p_j$ kills $(x_j C)_e$.

**Every such map $\psi:C_e\to P_{<N+e}$ occurs.** Pull it back to $B_e$. Its value on $x_U v$ vanishes at each $p_j$ for $j\in U$. Divide by $\pi_U$ to recover $\varphi$ of degree below $N$ on the monomial basis. Since $\psi(A_i x_V v)=0$, we can cancel the nonzero polynomial $\pi_V$ to recover all the required equations. This proves the claimed correspondence in both directions.

Interpolation at the marked points and $N+e-n-1$ other points now allows arbitrary functionals on the respective sections and arbitrary functionals on $C_e$ at the other points, independently. Counting them proves the identity. It also explains why the [spanning maps in Lean][maps] suffice even if the extra set is empty.

## Which inequality is tight?

Use [the direct substitution](Fields.md) $x_i\mapsto x_i+x_{n+1}$ on an input with normalized dimensions $H_e$. Every section then has dimension $rH_e$ and the whole quotient has dimension $r(H_e+H_{e-1})$. The identity proves that this particular output has normalized dimensions

$$
N H^+_e=(N+e)H_e+(N+e-n-1)H_{e-1}.
$$

This is equality in the [single-tuple step][up] in every positive degree under $N\ge n$. Degree zero follows from $H_0=H^+_0=1$. The [proposition about infima][inf] can still have slack because other outputs may have smaller quotients. In the [comparison][average], the weight on $H_{e-1}$ can be zero but the weight on $H_e$ remains positive. No strict inequality $dm>n$ is needed.

For $d=m=2$, start with $x_1x_2,x_3x_4$ in four variables. The input dimensions are $1,4,4,0,\ldots$. In degree two the expanded quotient has dimension **28**. The five marked points account for 20 and the one extra point accounts for the remaining eight. In degree three all five sections vanish, yet the two extra points contribute four dimensions each. Dropping the extra term would miss the entire quotient in that degree.

**The inequality for infima is strict on the same example.** In four variables any two size-$r$ quadrics have at most $2r$ independent image vectors in degree two, so $h_2\ge 6-2=4$. Our pair attains this and gives $h_3=0$. In five variables take

$$
x_1x_2,\qquad x_3x_4,\qquad x_1x_5+x_3x_5+x_2x_4.
$$

The first two cover six of the ten cubic monomials. Modulo those six, multiplying the last quadric by $x_3,x_4,x_2,x_5$ gives the four remaining monomials $x_1x_3x_5,x_1x_4x_5,x_2x_3x_5,x_2x_4x_5$ respectively. Hence $h^+_3=0$. Proposition 7.2 in degree three reads $0\le8$, despite equality for the constructed tuple. The proof uses only that direction. This degree is beyond the positive part of the prediction in five variables.

The [integer script](count.py) uses arithmetic in the field of 16 elements, with $p_j$ represented by the consecutive bit patterns starting at zero and $q_1=t^2$, $q_2=t^2+1$. It constructs the expanded matrices and computes ranks by elimination. It checks one generating pair for every binary subspace of quadrics of dimension at most two in three and four variables, plus a size-two matrix input. Run `python3 -I -B count.py` and compare [the output](count.log). The general equality is a written argument.

[construct]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/AddingMatrix.lean#L43-L87
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/Statements.lean#L30-L35
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/prelim.tex#L3
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/boolean.tex#L93-L104
[dual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/boolean.tex#L106-L118
[free]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/FreeModuleQ.lean#L48-L73
[maps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/AddingMatrix.lean#L112-L149
[up]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo.lean#L54-L75
[inf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/tex/boolean.tex#L7-L37
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000212-weak-froberg-conjecture/lean/Froberg/CharacteristicTwo/Operators.lean#L59-L77
