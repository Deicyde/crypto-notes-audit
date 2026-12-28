# Note 170 · At what depth can the proof actually count?

**Five, with the [syntax of the paper][syntaxPaper] and [Lean][depth].** Fix $q\ge2$. Consider [the counting contradiction][count] on $N>q$ points with $q\nmid N$. A variable says whether a given $q$-set belongs to a proposed partition. Each point must belong to exactly one selected set.

* Through depth **four**, refutations require exponential size in a power of $N$ in **every** fixed system, even with gates counting modulo $q$ itself.
* At depth **five**, one fixed complete system with those gates has polynomial-size refutations for all such $N$.

The first result uses [Theorem 12.1][lower]. The second supplies an independent short proof for the [incomparability argument][simulation]. This resolves a potential objection to the proof. The paper can use constant depth on the easy side, but the cost of exposing a counting gate consumes five levels before the proof does anything else. Neither [the paper][paper] nor the [formal statement][lower] promises that *every* complete system achieves depth five.

## Why earlier levels cannot use the wide gates

The [depth convention][depth] makes negation free but does not flatten an OR across a negation. Write $P_r(L)$ for the predicate that the number of true entries of list $L$ equals $r$ modulo $q$. The [step axiom][axioms] has sides

$$
A=P_r(L,x),\qquad B=(P_r(L)\land\neg x)\lor(P_{r-1}(L)\land x).
$$

Even with atomic inputs these have depths one and three. The first implication $\neg A\lor B$ has depth three by flattening. The reverse $\neg B\lor A$ has depth four. Their conjunction has depth five. Compound inputs cannot lower these minima.

Fix the system and let $b$ bound the arity of every MOD written in its finite ordinary rules, before substitution. In a refutation through depth four replace every wider gate by false. This need not preserve the values of the lines. It **does** preserve legality, since none of the step axioms can occur and every wider gate inside an ordinary rule instance comes from a substitution. The replacement commutes with instantiating that rule. The nullary MOD axioms remain available. Input clauses and the final false constant are unchanged.

Now expand the remaining bounded gates by their truth tables into ORs of ANDs of signed arguments. Use constants for empty cases. Translate the finite ordinary rules the same way, retaining soundness, and include the finitely many translated nullary axioms as ordinary rules with no premises. This commutes with substitution as well. Each original gate layer costs at most two layers. Unbroken runs of like ordinary connectives remain unbroken. The size increase is bounded by a constant depending on $b$, since only MOD gates duplicate operands and there are at most four on a path.

Use the resulting fixed ordinary rules in a system of any prime modulus $p$ not dividing $q$. The translated refutation has depth at most eight. Theorem 12.1 now gives size at least $2^{\Omega(N^{\varepsilon_p/9})}$ for the original refutation too. Applied to [Theorem 1.1][php] with $p=2$, the translation gives a lower bound $2^{\Omega(n^{1/108})}$ through depth four for every fixed modulus at least two. For depth one a [direct resolution argument](Rectangles.md) gives a stronger check.

## A depth-five proof with finitely many rules

Start with [a complete system][exists] and add the finitely many sound schemes below. Write $U\to V$ for $\neg U\lor V$. For $q$-tuples of formula placeholders $a,b$ and a placeholder $x$, write $S(a,x,b)$ for the **list of $q$ separate premises**

$$
b_r\leftrightarrow((a_r\land\neg x)\lor(a_{r-1}\land x)),\qquad r\in\mathbb Z_q.
$$

No conjunction of the list is needed. In each use, the tuple at a prefix $L$ consists of the actual formulas $P_r(L)$. Thus every displayed transition premise is a step axiom. At the level of the schemes, the entries are just propositional variables. The premises say $b_r=a_{r-x}$, even if several coordinates of $a$ are true or none is true.

**Count by points.** Concatenate the lists of variables incident to each point. Begin with $P_0([])$. Suppose the current prefix has residue $r$. For each candidate $X$ in the next point's list, derive $X\to P_r(L)$ from $P_r(L)$. Move through that list in order, deriving that same conditional assertion for successive prefixes and incrementing its residue just once, at $X$.

These are fixed sound schemes. From $X\to a_s$ and the transition at $X$ infer $X\to b_{s+1}$. At another entry $Y$, use $X\to a_s$, the transition at $Y$ and the input clause $\neg X\lor\neg Y$ to infer $X\to b_s$. Only the transition premise for the new residue is needed in each of these two schemes, as counted in the script. At the end combine the implications by $U\to P,V\to P\vdash(U\lor V)\to P$ and apply modus ponens with the point's positive input clause. This derives the new residue unconditionally. After all points, the full list has residue $t=N\bmod q\ne0$.

**Change the order.** To exchange adjacent entries $x,y$, use the four transitions from the same prefix through $x,y$ and through $y,x$. Infer componentwise implications from the old end tuple to the new one. This is sound since both paths shift the initial tuple by $x+y$. Propagate the implications one position at a time through the common suffix. From all $a_r\to a'_r$ and transitions $S(a,z,b),S(a',z,b')$, infer each $b_r\to b'_r$. Modus ponens transfers the residue of the whole list. Sort by adjacent exchanges until identical variables occur together.

**Count by blocks.** Each variable occurs exactly $q$ times. Starting from the axiom $\neg P_t([])$, carry the negated residue through each group of $q$ copies. The $q$ consecutive transitions on the same variable shift the tuple by zero modulo $q$. This yields the negation of the established residue on the sorted list. Infer false.

All schemes use boundedly many placeholders and premises for fixed $q$. They can be listed before $N$ is known. Apart from the actual step axioms every line has depth at most two. For list length $L=q\binom Nq$, there are $O_q(L^2)$ exchanges, each requiring $O_q(L)$ lines, with $O_q(L)$ symbols per line. The initial point counting takes at most $O_q(L^2)$ lines. Thus $O_q(L^4)$ symbols suffice. The lower bound excludes any smaller **fixed depth** for polynomial size. Translating these finitely many extra rules to another complete system may add a constant to depth, as allowed in [the formal simulation][translate].

## Checks and limits

Run **python3 -B threshold.py** and compare [the output](threshold.log). The [script](threshold.py) exhausts all starting Boolean tuples for the transitions and all ordered tuple pairs for propagation at moduli 2, 3 and 6. It checks incidence lists, point clauses, sorting, depth and symbol counts for three actual counting instances. It counts a proof schedule without exporting every formula. It does not test the asymptotic lower bound. The general arguments are by hand, with no new upstream Lean build.

[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Principles.lean#L35-L40
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L44-L56
[php]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Statements.lean#L25-L29
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/moduli.tex#L7-L20
[simulation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Incomparable.lean#L8-L29
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L49-L73
[axioms]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean#L91-L126
[exists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Background/OrdinaryFrege.lean#L121-L124
[translate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Sanity/Reckhow.lean#L128-L166
[syntaxPaper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/tex/prelim.tex#L7-L25
