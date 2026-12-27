# Note 220 · Can an entangled state evade the inequality at zero penalty?

**No.** At $\Delta=0$ the [main theorem][paper] has no margin for error. The whole 28-system state can still be entangled. Nevertheless the four originals have an ordinary joint probability distribution in suitable local bases. In fact, even if only the $c$ and $d$ families contribute zero, the unpenalized Zhang–Yeung expression is nonnegative. This gives a direct check independent of the approximate copy lemma and its limiting argument.

## Why the originals become classical

Fix one family with at least four members and zero contribution to the [directed sum][defs]. For fixed $X$ the numbers $S(X|Y)$ over the other members have nonnegative pair sums by weak monotonicity. Each row sum is therefore nonnegative, and zero total forces every row sum to vanish. Then every pair sum vanishes. There are at least three entries per row, so they all vanish. This also follows from the [formal penalty argument][penalty] applied to this family alone.

Choose distinct members $X,Y,Z,T$. Weak monotonicity and strong subadditivity give

$$
0=-S(X|T)\le S(X|YZ)\le S(X|Z)=0.
$$

Thus $I(X;Y|Z)=0$. By [Hayden, Jozsa, Petz and Winter, Corollary 7][markov], the marginal on $XY$ is separable. This is the step that needs an actual quantum state. The [abstract entropy table][table] witnessing independence need not obey this implication.

Write the marginal as a finite mixture of pure products. Both conditional entropies are nonnegative for any such mixture, by concavity of conditional entropy (apply strong subadditivity with the component index). Grouping any two positive-weight components against the rest shows that their normalized mixture must itself have both conditional entropies zero.

For these two products let $u,v$ be the absolute inner products of their vectors on $X,Y$. With relative weights $p,1-p$, two pure states of overlap $t$ have mixture eigenvalues

$$
\frac{1\pm\sqrt{1-4p(1-p)(1-t^2)}}{2}
$$

apart from extra zeros, by their two-column Gram matrix. Entropy is strictly decreasing in $t$ for $0<p<1$. The equal entropies of $X,Y,XY$ therefore force $u=v=uv$. The two products coincide up to phase or are orthogonal on both sides. Merging duplicates gives matching orthonormal lists $x_i,y_i$ and weights $p_i$.

Let $P$ project onto the span of $x_i\otimes y_i$. The full state has zero weight on $I-P$, so positivity forces $\rho=P\rho P$ with identities on all other systems understood. Tracing out $Y$ kills every block with different indices on the two sides. This makes $X$ classical even in the presence of all remaining systems. The projections for distinct families commute. Taking one original and one spare per family proves the claim about the joint distribution.

## Why two families suffice

If just $C,D$ have zero contributions, the original state now has classical records $c,d$ and arbitrary conditional states $\rho_{AB}^{cd}$. In each block append $E$ in state $\rho_A^{cd}$ independently of $AB$. Then $ECD$ has the same state as $ACD$ after relabeling, and $I(AB;E|CD)=0$. Substitution in the [five-system inequality][five] gives exactly $\mathrm{ZY}\ge0$. The other families have nonnegative total contributions, so Theorem 1.1 follows on this entire class.

## A separate check for positive penalties

The [shorter construction][layout] lists eleven explicit projectors for twelve required sets. Missing $ab$ would leave the $-S(ab)$ term in the [five-system expansion][collect] uncontrolled. But the substitution changes only the first tensor factor in the [original construction][theta]. The untouched factor $F_{A_s,B_{s+2}}$ is [by definition][tie]

$$
(\Pi_{a_3 b_3}\otimes\Pi_{c_6 d_6})\Pi_{a_3 b_3 c_6 d_6}.
$$

It includes the twelfth projector, with the larger set acted on first. The other ties use $c_4,c_5,d_4,d_5$ and are disjoint from this block. Lean [assigns slot three to the pair][slots] and [bounds all the reserved sets at once][flat]. This resolves the specific missing-term objection without assuming that nested projectors commute.

## Checks and limits

The [exact replay](records.py) takes partial traces using sparse integer amplitudes. It checks all 172 directed terms on a coherent 28-qubit superposition of 16 repeated words. It also checks the 112 terms for $C,D$ on a second state with equal probabilities for $c=d=0$ and $c=d=1$. In those blocks $AB$ is proportional to $2|00\rangle+|11\rangle$ and $|00\rangle+2|11\rangle$ respectively. Its unconditional partial transpose has eigenvalue $-2/5$, so $AB$ is entangled. Writing $h$ for binary entropy, direct substitution gives $\mathrm{ZY}=1-h(1/10)+3h(1/5)>0$.

The fourth member matters to the argument. For the three-qubit state proportional to $|100\rangle+|010\rangle+|001\rangle$, all six conditional entropies vanish. Each pair has a partial transpose with a principal minor of $-1/9$, impossible for a separable state. The actual family sizes are six and eight.

The independent proof treats finite-dimensional states with the stated exact zeros. It gives no estimate for small positive contributions or for limits of states of growing dimensions. We reviewed source definitions and the five-system lemma without rebuilding Lean. See the [replay log](records.log).

~~~sh
python3 -B records.py | diff -u records.log -
~~~

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/intro.tex#L20-L36
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Definitions.lean#L63-L91
[penalty]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L28-L45
[markov]: https://arxiv.org/pdf/quant-ph/0304007#page=5
[table]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L49-L77
[five]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Tables.lean#L75-L90
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L86-L98
[collect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/inequality.tex#L100-L105
[theta]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/copy-proof.tex#L12-L16
[tie]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/tex/norms.tex#L101-L105
[slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L14-L28
[flat]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L90-L104
