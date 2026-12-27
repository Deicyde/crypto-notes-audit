# Note 210 · Can fixing a kernel destroy the affine fit argument?

**Yes, on inputs allowed by the inverse theorem. Both proofs avoid the problem.** In the example below every choice of the original kernel and last pair makes the entropy bound needed by Lemma 6.2 grow with the dimension, even if we can choose a different affine map for each choice. The paper explicitly warns of this danger. Its resampling step brings the average bound down to six bits. Lean fixes an original pair but measures agreement on the full domain first.

This tests the argument for [Theorem 2.1][rank], the rank estimate used in [Proposition 8.3][input] to get a trilinear form for the [inverse theorem][main]. We found no failure of that implication.

## A family of allowed derivatives

Take odd $n\ge3$, put $N=2^n$, and identify $G=\mathbb F_2^n$ with the field of order $N$ in a basis starting with $e=1$. Let $\pi$ set coordinate zero to zero, $\lambda(a)=\pi(a^3)$, and use the coordinate dot product. Put

$$
P(x)=\sum_{3i+2<n}x_{3i}x_{3i+1}x_{3i+2},\qquad
f(x)=(-1)^{P(x)},\qquad
Q_a(x)=P(x+a)-P(x)+x_0(\lambda(a)\cdot x).
$$

Here $\|f\|_{U^4}=1$ and we can take $\delta=1/2$. The correlation of the derivative with the phase of $Q_a$ is one if $\lambda(a)=0$ and $1/2$ otherwise, since the two bits in the extra product are then independent and fair. This meets the [formal input conditions][call] with $A=G$ and [exponent one][large]. The proof is free to choose other quadratics too.

The Hessian is $\varphi(a)=B_a+R(\lambda(a))$, where $B_a$ is linear in $a$ by the third difference of the cubic and $R(z)=ez^\top+ze^\top$. For $z_0=0$ the rank of $R(z)$ is two or zero. Thus **all** additive quadruples qualify at rank threshold two, and also at the larger threshold in Lean. In fact $a\mapsto B_a$ itself fits everywhere to rank two.

## Every original choice fails the entropy test

Write the [uniform quadruple][law] as $(c+h,c+d+h,c,c+d)$ with $c,d,h$ independent uniform. Put $w=(c,c+d)$ and draw $y$ uniformly in the discrepancy kernel $V$. Expanding cubes gives discrepancy $R(z)$ with

$$
z=\pi(dh^2+d^2h).
$$

If $z=0$ then $V=G$. Otherwise $V^\perp$ is spanned by $e,z$ and uniquely identifies $z$ as its only nonzero vector with first bit zero.

For $d\ne0$ the map before projection has kernel $\{0,d\}$ and image $d^3 U$, where $U=\{t^2+t:t\in G\}$ has dimension $n-1$. Projection doubles the fiber size exactly when $1\in d^3 U$. Cubing permutes nonzero elements since $n$ is odd. Thus $N/2-1$ choices of $d$ give four possible $h$ per observed kernel, $N/2$ give two, and $d=0$ gives all $N$. They are equiprobable even after learning $y$. Consequently

$$
H(a_1\mid w,V,y)=\tfrac32+(n-2)/N,\qquad
\Pr(V=G)=(4N-4)/N^2.
$$

Fix any supported $(w,V)$ and any affine matrix map $L$. For this conditional law [Lemma 6.2][score] needs an upper bound on

$$
2n-H(a_1,y)+H((\varphi(a_1)-L(a_1))y\mid y).
$$

* When $d\ne0$ the first two terms alone give at least $n-2$.
* When $d=0$ both variables are independent uniform. For half the $y$ we have $y_0=1$. Erasing the first output bit then gives $\lambda(a_1)$ plus an affine function of $a_1$. For each nonzero difference between inputs at most four ordered pairs give equal outputs, since the affine difference is constant and the projected cube difference has fibers of size at most four. Including equal inputs gives collision probability at most $(N+4(N-1))/N^2$. Jensen's inequality gives entropy at least $n-\log_2 5$ for these $y$.

So even the best original choice costs at least $(n-\log_2 5)/2$ bits. At fixed rank two no constant times the rank suffices as $n$ grows.

## Where each proof recovers

[The paper][copy] redraws $V'$ given $(w,y)$ independently of $a_1$ and sets $S=(w,V')$. The law of $(S,y)$ matches that of $(w,V,y)$, preserving the average rank estimate and giving $H(y\mid S)\ge n-2$ here. Moreover $H(a_1\mid S,y)=H(a_1\mid w,y)\ge n-2$ by the chain rule, since $H(a_1\mid w)=n$ and $H(y\mid a_1,w)\ge n-2$. In general the first residual entropy can only decrease on further conditioning. The second residual lies in the image of the matrix whose average rank was preserved.

Here take $L(a)=B_a$. For $y_0=0$ the residual has at most two values. The event $y_0=1$ has probability $\Pr(V=G)/2\le 2/N$. The average bound needed by the lemma is now at most $4+1+2n/N\le6$.

Lean [fixes a base point][pairs] and works with translated pairs. For residual $g$, its [misfit][mode] is minus the base-$p$ logarithm of the **full-domain** probability of being in $A$ and attaining the most frequent value there. For any random $a$ supported on $A$, each fiber has size at most $p^{n-\mathrm{misfit}}$, giving $\mathrm{misfit}\le n-H(a)+H(g(a))$ in base $p$. Lean applies this given the pair sum and $y$ **before** [selecting a pair][exchange]. In our example the fit $a\mapsto B_a y$ has misfit at most one throughout every proper kernel, even after translation. This follows because $y_0=0$ there.

For the selected pair, the mean misfit plus the mean rank of the additivity error is at most $(48C_M+5)r$, where $C_M$ is Lean's Marton constant. [Linearization][linear] increases misfit by at most the rank of the correction, so the new mean $m$ is at most $10^7(48C_M+5)r$. [Two fresh uniform inputs][back] both attain the most frequent residual with probability at least $p^{-2m}$ averaged over the kernel, by Jensen. The kernel has density at least $p^{-r}$. Counting these agreements in the other order gives rank and density exponent at most $r+2m+1$, within the formal constant. This step needs no remaining randomness in the original pair.

## Reproduction

[Four.lean](Four.lean) proves the four-solution bound for any additive projection with kernel contained in $\{0,1\}$ and any additive perturbation over a field with $3\ne0$. Affine constants cancel. See the [standalone Lean 4.34.1 check](Four.log). The entropy argument is on paper. We did not rebuild the upstream project.

[The finite check](exchange.py) reconstructs all quadratics, tests their correlations and counts fibers for $n=3,5,7,9$. It checks all offsets $c$ through dimension five and three offsets thereafter, all 64 projected linear changes at dimension three, and the resampled joint law exactly through dimension five. The [log](exchange.log) gives the conditional entropy of $a_1$ given the last pair, the kernel and $y$, with the original and redrawn kernels. At dimension nine this goes from $775/512$ to about $7.9883$ bits.

With Lean 4.34.1 and Mathlib available via LEAN_PATH, run both commands from this directory.

~~~sh
lean -j1 -DautoImplicit=false Four.lean
python3 -B exchange.py | diff -u exchange.log -
~~~

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/intro.tex#L17-L29
[input]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/trilinear.tex#L64-L89
[call]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/InverseU4.lean#L33-L55
[large]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/Background/Averages.lean#L59-L61
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/exchange.tex#L13-L26
[score]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/quadruples.tex#L24-L44
[law]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/quadruples.tex#L46-L56
[copy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/tex/quadruples.tex#L78-L97
[pairs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/FreimanRuzsa/Exact.lean#L24-L45
[mode]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/FreimanRuzsa/Misfit.lean#L17-L59
[exchange]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/FreimanRuzsa.lean#L80-L110
[linear]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/FreimanRuzsa.lean#L112-L136
[back]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000210-gowers-u4-polynomial-inverse/lean/GowersFour/FreimanRuzsa/Misfit.lean#L70-L104
