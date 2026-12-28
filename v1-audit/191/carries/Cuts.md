# Can one endpoint conceal a wrong computation?

**On every product of Lemma 7.2, one scalar test already suffices.** It is the determinant of the residual translation with a column of the product. The other column alone can miss the final counter check. On the halting paths actually used in Theorem 1.3 even that ambiguity disappears.

## Matching the carries at each cut

Use [the paper’s blocks and place values][digits]. Let $T$ be the translation, $h=(r,s)$ any desired vector and $B_i=\beta_i x_i$, zero outside $1,\ldots,L$. Subtract $s$ from digit zero and $r$ from digit one, giving $d_i$. Run [the recurrence][recurrence] **forward**, without imposing any right endpoint,

$$
c_0=0,\qquad c_1=-d_0,\qquad c_{i+1}=c_{i-1}-\varepsilon_i Kx_i c_i-d_i\quad(1\le i\le L).
$$

After block $k$, write the remaining product’s translation as $P_k\phi_{k+1}+Q_k\phi_k$. For every $0\le k\le L$,

$$
T-h=(P_k+B_k-c_k-r\mathbf{1}_{k=0})\xi_{k+1}
    +(Q_k-B_{k+1}-c_{k+1})\xi_k.
$$

Indeed the partial sum of the adjusted digits through $k$ telescopes to $-c_k\xi_{k+1}-c_{k+1}\xi_k$. Compared with the prefix translation, the unadjusted sum omits $B_k\xi_{k+1}$ and includes $B_{k+1}\xi_k$ from the next block. The [prefix action][prefix] adds the two suffix coordinates in this same basis. At $k=0$ digit one has yet to be adjusted, giving the extra $-r$.

For a hit, both coefficients vanish since [the determinant is a unit][det]. In the [computation pattern][pattern] cut at $k=3j$ just before separator $C_j$, for $j\ge1$. Then $B_k=-6b_j$, $B_{k+1}=0$, and $(P_k,Q_k)=(6b_j+w_j,y_j)$. Thus $c_{3j}=w_j$, $c_{3j+1}=y_j=(-1)^j z_j$, exactly the [tail convention in Lean][tail]. At $k=3j-2$, just before $A_j$, one gets $(P_k,Q_k)=(y_{j-1},6a_j+u_j)$. In particular the two methods agree on the sign at each change of parity.

## Which endpoint matters?

Now $h=(r,0)$, $L=3\ell+1$, $\ell\ge1$. The final cut gives

$$
\det(\xi_{L+1},T-h)=(-1)^{L+1}c_{L+1},\qquad
\det(\xi_L,T-h)=(-1)^L c_L.
$$

Here $c_1=0$. If there is an active operation, the [persistence proof][persist] applies up to and including operation $\ell$. That induction uses neither right endpoint. The last digit gives

$$
6+c_{L+1}=6b_\ell+w_\ell-400z_\ell.
$$

At a persistent index the right side has magnitude at least 204 and $z_\ell\ne0$. Thus neither determinant vanishes. If every operation is passive, all separator carries vanish, $r=6a_1$, and all ratios and links agree. Now $c_L=0$ and $c_{L+1}=6(b_\ell-1)$. Hence **the first displayed determinant vanishes exactly on a hit**, for any signed $r$. For $r=6$ the single guess $a=1,b=2,\rho=2$ passes the other determinant while missing the target.

This last example tests a bare guess. For a [first-arrival path][graph] with $r=6\cdot2^n$, the ratios, links and edge guards already give a genuine halting run. The [machine is chosen to clear its counters][machine], so $b_\ell=1$ follows independently. Both one-column tests then suffice separately. The columns here belong to the initial pattern before any terminal loops. They vary with the word.

[The replay](cuts.py) multiplies the [integer affine matrices][matrices] directly. It checks 14,480 short guesses covering every ratio, a 16-step clearing path, [Remark 7.3][remark] with and without alternating signs, and general blocks with nonzero boundary terms. It includes off-axis and negative targets. Across 66,789 axis tests on alternating patterns, the first determinant had exactly the 20 true hits. The second accepted 33 additional unfinished guesses. [The log](cuts.log) counts 1,061,128 checks at individual cuts. These finite tests supplement the argument above.

[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L11-L45
[recurrence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Digits.lean#L68-L86
[prefix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Digits.lean#L30-L58
[det]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Digits.lean#L60-L66
[pattern]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L49-L84
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L61-L95
[persist]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L86-L112
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L119-L150
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/machines.tex#L10-L17
[matrices]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Group.lean#L123-L145
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L115-L117
