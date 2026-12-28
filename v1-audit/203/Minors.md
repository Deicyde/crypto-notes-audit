# Notes 203 and 204 · How often can a nonzero determinant disappear?

**A fixed binary determinant can vanish on all but a fraction $2^{-(D+1)(K-2)-1}$ of the window centers.** This happens with exactly $D+1$ errors in the actual label space of Note 204, for arbitrarily large lengths. On the **same errors**, an explicit determinant in powers of field elements is nonzero on at least $1-4\delta$ of the centers. Lemma 5.4 uses the rank of the whole matrix, so it survives this test.

The distinction matters because [Theorem A.1 of Note 203][twists] guarantees distance separately for each tuple of powers. The [formal statement][formal] puts the tuple outside the distance test. It gives no such guarantee for adding words from different tuples. The [motivation involving bits][why] leads directly to this problem. The downstream proof uses the [local version of the guarantee][local].

## A word from the actual construction

Use [Note 204’s parameters][constants] with $D=100d\ge100$ and even $K$, and write $m=D+1$, $b=K/2-1$, $s=2b+D$ and $M=2bm$. We need $e\ge ms$ and $\nu\ge4$. Both are available. In the paper one can take a sufficiently large prime $e$ and then [sufficiently large requested lengths][length]. The [Lean construction][choice] takes $K\ge4D$, $e>2^{40K^3}$ and [depth at least five][depth]. The partition needed to construct the local codes [exists at that very exponent][partition] with $r=K^2$ and $L=4K$. In particular $mK\le r$ and $12r/2^L\le2^{-K}=\delta$ there.

Let $F=\mathbb F_{2^e}$, $q=|F|$. The [selected eigenspace][labels] $Z\subseteq F^G$ is **linear over $F$**, even though the positions are numbered over the binary field. The construction gives $n_F=\dim_F Z\ge |G|/q^{27}=q^{8\nu-27}\ge q^5$ by [the group order][order]. This uses the dimension estimate before changing scalars. Even the weaker field dimension bound $q^5/e\ge q^4$ from the Lean record alone suffices in what follows. We do not assume that particular matrix entries or constants lie in the eigenspace.

Choose a generator $u$ of the multiplicative group of $F$ and a nonzero binary linear functional $\ell$ on $F$. At [the zero offset of any window type][window], the symbol of a label is its value at the center $g$. Read the $s$ bits

$$
B(y)=(\ell(u^j y))_{0\le j<s}
$$

of such a symbol. They can be completed to a binary coordinate system. Put the errors at the $m$ labels

$$
z_i=u^{si} f,\qquad 0\le i<m,
$$

where $f\in Z$ will be chosen below. For uniform $x\in F$, the $ms$ bits in all $B(u^{si}x)$ are independent and fair. Indeed $1,u,\ldots,u^{ms-1}$ are independent over the binary field since $u$ has degree $e$. A dependence of the bit functionals would make $\ell$ vanish on every multiple of a nonzero field element.

## A binary minor with very small support

For each symbol let $A$ and $B'$ be the products of the first and second blocks of $b$ bits respectively. Let $T$ be the column containing 1 followed by the last $D$ bits. Use the $m$ entries of $AT$ as rows and the $m$ entries of $B'T$ as columns of the [pairing][pairing]. These are fixed monomials of degree at most $K/2$. For $x=f(g)$ and $y_i=u^{si}x$, the matrix is

$$
\sum_i A(y_i)B'(y_i) T(y_i)T(y_i)^\top.
$$

It is invertible exactly when every one of the $M$ block bits equals 1 and the $m$ final bit strings are affinely independent. This follows by factoring it as a square matrix of columns $T(y_i)$, a diagonal matrix and the transpose. For uniform $x$ the probability is

$$
p=2^{-M}\prod_{j=1}^{D}(1-2^{-j})\le (3/8)2^{-M}.
$$

Indeed subtract the first bit string from the others and ask for a basis of the binary $D$-space. Some $x_0\ne0$ passes.

**The center values of a label need not be uniform.** To choose an actual label, group the nonzero coordinate evaluations on $Z$ by proportionality over $F$. They span its dual since all coordinates together distinguish the labels. There are at least $n_F$ classes. Choose a center $g_0$ from a smallest class, which occupies at most $1/n_F$ of $G$. Draw $f$ uniformly subject to $f(g_0)=x_0$. At every center with a nonproportional nonzero evaluation, $f(g)$ is exactly uniform by independence of the two linear forms. Zero evaluations cannot pass. Thus some $f$ passes at $g_0$ and on at most

$$
p+1/n_F\le (3/8)2^{-M}+2^{-4e}<2^{-M-1}
$$

of the centers in total. The $m$ labels are distinct since $f$ is nonzero and the scalars are distinct.

## Why the test still works

On both axes of the pairing use $1,y,\ldots,y^D$ instead. Binary expansion writes each monomial as a product of at most $D\le K/2$ factors of the form $y^{2^j}$. The determinant is the square of the Vandermonde determinant on the $m$ values $y_i$. It is nonzero precisely when $f(g)\ne0$. The [distance of the two-sided code][distance] bounds the exceptional fraction by $4\delta$. This is an independent witness for the same word and all 15 window types. At the chosen center the syndrome really does require $m$ errors. Each error contributes at most one to the rank, and the binary minor already has rank $m$. The word itself gives the matching upper bound.

For general errors, [the paper][tensor] tests whether **some** choice of powers witnesses nonvanishing. [Lean transfers rank][rank] using the two linear changes of coordinates. It then [fixes one power minor][fixed] before expanding the determinant. Every term uses the same list of powers because each row and each column occurs once. Only the error labels vary across terms. This is exactly the restriction in [the local product estimate][products] imported from Note 203. The [sliding argument][slide] thus bounds the probability of **small rank**, as required by [the count of odd buckets][test] in [Theorem 7.1][main]. This also rules out a shortcut that tries to propagate the original nonzero binary determinant itself.

## Check and scope

Run `python3 -B minors.py | diff -u minors.log -` here. [The checker](minors.py) enumerates all field values, verifies the bit patterns and evaluates both determinants directly for three small examples. At $D=2,K=4,e=13$ it finds [48 versus 8,191 successes out of 8,192](minors.log). These small parameters test the algebra only. The full-size construction, conditional averaging and proof dependency checks above are written arguments. No upstream Lean build was run for this check.

[twists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/twists.tex#L5-L9
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Statements.lean#L161-L168
[why]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/tex/twists.tex#L3
[local]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000203-tanner-codes-constant-rate/lean/Tanner/Twists/LocalCodes.lean#L119-L152
[constants]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/construction.tex#L27-L45
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/test.tex#L14-L17
[choice]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/Constants.lean#L63-L94
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/Constants.lean#L35-L38
[partition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/TannerCode/Partition.lean#L67-L83
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/Labels.lean#L73-L107
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/TannerCode/Group.lean#L115-L116
[window]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/Windows.lean#L30-L40
[pairing]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Heavy/Pairing.lean#L20-L27
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Construction/TwoSided.lean#L69-L83
[tensor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/tex/heavy.tex#L43-L60
[rank]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Heavy.lean#L25-L60
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Heavy.lean#L64-L95
[products]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/TannerCode/Code.lean#L58-L79
[slide]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Heavy/Sliding.lean#L19-L45
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Test.lean#L103-L125
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000204-testable-codes-log-redundancy/lean/TestableCodes/Main.lean#L19-L39
