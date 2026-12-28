# Note 161 · Can Lean's map deliver the paper's sharper Lemma 7.3?

**The formal construction faces a rank obstruction.** For sufficiently large lengths at the paper's target degree, every choice of parameters satisfying the [Lean criterion][leanMap] gives outputs spanning all $mm'$ bilinear coordinate products. The [paper][sharp] allows only $m'\gamma$ outputs, with $\gamma$ eventually much smaller than $m$. Even removing every linear redundancy would leave too many. This quantifies a [disclosed difference][scope]. Below we check the paper's separate construction and the weaker bound actually used for Theorem 1.3. Both routes work.

## What the parameters force

Let $\ell$ index the paper's lengths $m,m'\ge4^\ell$ and write $\gamma=2^L$, where $L=o(\ell^{1/6})$. In [Lean's map][map] both sets of coordinates are injected into a box with $q$ coordinates of $b$ bits each. The proof requires some $\kappa\ge1$ with

$$
bq\ge 2\ell,\qquad (b+2)b\lfloor q/\kappa\rfloor<L,
\qquad h=2\cdot 2^b\cdot 2^\kappa\kappa.
$$

Here $h$ is the number of derivatives allowed at **each** binary digit. The first inequality follows from fitting the input. In particular $b\ge1$.

If $h<q$, then $r=\lfloor q/\kappa\rfloor\ge2^\kappa$, so $2^\kappa<L$. Also $q<(r+1)\kappa\le2r\kappa$. Consequently

$$
2\ell\le bq < 2br\kappa < L\kappa < L\log_2 L.
$$

Thus **$h\ge q$ whenever $L^2\le2\ell$**. This applies eventually, and already at $\ell=2^{100}$ with the printed choices, where $L=1{,}167{,}297{,}300{,}000$. The calculation permits arbitrary extra coordinates, arbitrary injections and either order of the input lengths.

## Why all orders cost $mm'$ even after linear compression

Write $I,J$ for the two sets of exponent vectors. Work over the two-element field. For each vector $c$ in the box choose the derivative mask at digit $j$ to be the set of coordinates where $c$ has digit $j$ set. All such masks are allowed. By the [recursive definition][digits], on a monomial of exponent $a$ this operator returns zero unless every set bit of $c$ is set in $a$. Otherwise it returns the monomial of exponent $a-c$. Indeed taking sections first handles the higher digits, and ordinary differentiation kills even exponents and lowers odd ones by one.

For $c\in I$ and $v\in J$, look at the coefficient of exponent $v$ after multiplication by the second polynomial. It contains $x_c y_v$. Every other term has the form $x_a y_{v+c-a}$ with $a$ a strict bitwise extension of $c$. Hence a descending order by the count of set bits recovers every coordinate product. Equivalently these rows have a triangular minor with unit diagonal. The products are linearly independent as functions, by evaluation on pairs of unit vectors. This proves the rank claim. It only rules out compression preserving the output span. A different map may satisfy the exposing property with fewer outputs.

## What if the fixed construction already works for a smaller degree?

There is a second obstruction, independent of the proof's sufficient degree condition. In the [actual fixed-$A$ construction][fixed], fix any $A\ge1$ and set $n=m'$, $N=2^b$ and $q=q_0+2+\lfloor\log_N n\rfloor$. Both $N$ and $q_0$ are fixed. We may take the auxiliary budget $u$ large enough for this application. Even the coefficients using **no** derivatives have rank $|I+J|$, since each sum has a nonempty support disjoint from all the others.

By Cauchy–Schwarz, $|I+J|$ times the number of quadruples $i+j=i'+j'$ is at least $(mn)^2$. The full box has

$$
\left(N^2+2\sum_{j=1}^{N-1}j^2\right)^q
=N^{3q}\left(\frac{2+N^{-2}}3\right)^q
$$

such quadruples. Since $N^q=O(n)$ and $m=n^{1-o(1)}$, the rank is at least $n^{1+\delta-o(1)}$ with $\delta=\log_N(3/(2+N^{-2}))>0$. But the target $n\gamma$ is $n^{1+o(1)}$. This bound also holds for every embedding of the two input sets. The fixed-$A$ result allows a fixed positive power loss, so the obstruction is consistent with Lean.

## Does the paper have an independent way through?

Yes. The key change is how much room it takes to build [the families of supports][families] for raising the order. Lean [uses disjoint sets of variables][disjoint]. We checked that the paper's much smaller space suffices by constructing all families from **one** binary matrix.

Use the [printed parameters][parameters] $N=2^{b'}$, $h\ge64(b'+1)$, $\kappa=\lfloor h/64\rfloor$ and $h<|T|\le h+\kappa$. Choose $2N-1$ distinct labels $a$ in the field of order $2^\kappa$. For each label and each field element $\chi$, use the support of $D(\chi,a\chi)$, where $D$ is a binary linear map from $2\kappa$ bits to $|T|$ bits. A fixed choice of binary basis identifies the two field elements with the input bits.

* All input vectors with $\chi\ne0$ are distinct and nonzero. For any two distinct nonzero vectors the images under a uniform $D$ are independent uniform strings. The number of ones of the second outside the first has mean $|T|/4>16\kappa$. The [tail bound][tail] gives probability at most $2^{-4\kappa}$ of at most $4\kappa$ such positions. There are fewer than $2^{4\kappa}$ ordered pairs. Thus some $D$ works for all of them. Each nonzero image has weight greater than $4\kappa$ as well, covering comparisons with the zero vector.
* For each label the map in $\chi$ is linear. Requiring a set of fewer than $\kappa$ coordinates to be one gives an even number of solutions, since the solution set is empty or has positive dimension. This includes the empty constraint when zero is counted, exactly the convention of Lean's family condition.

These are the inputs of [the off-diagonal and diagonal cancellations][cancel]. In a mixed product the two distinct supports lose at least $\kappa$ derivatives, leaving order at most $h$. In a diagonal sum the terms missing fewer than $\kappa$ derivatives cancel when the zero vector is included. Removing that vector gives precisely the desired new term modulo the lower orders. The [determinant step][det] replaces the degree allowance $d$ by $2Nd+1$, charging at most a factor $2N$ in $d+1$ even starting at zero.

The [paper's digit argument][iterate] needs at most $128\lceil\log_2 q\rceil$ rounds per digit since each multiplies $h$ by at least $1+1/128$. Only the smaller box's $b$ digits are needed. At that point one factor in each section product is a bit, so coefficient extraction isolates every pair. The resulting $d+1$ is at most $2^{128b(b'+1)\lceil\log_2 q\rceil}\le\gamma$. The initial map lists only order up to $64(b'+1)$ at each digit and uses the [asymmetric box count][output], at most $3m'(q+1)^{64b(b'+1)}\le m'\gamma$. Thus the rank obstruction above does not apply to the paper's map.

## Effect on the theorem

The [formal referee][ref] calls the weaker lemma twice with **fixed** exponent $16A+7$, for lengths bounded by $nt^5$ and $nt^7$. Its budget tolerates the factor $t$ each time because $t^8\le u$. This gives the required $nu$ limit before [merging the lists][merge] and [splitting among helpers][split]. The [normal form][normal] and [Theorem 1.3][main] require the existence of fixed exponents, not the sharper estimates in Lemma 7.3.

## Checks and limits

Run **python3 -B rank.py** to reproduce [the finite checks](rank.log). [The script](rank.py) computes coefficient ranks directly, tests the triangular support condition, and exhausts all small coordinate constraints for two shared matrices. It uses integer arithmetic for the large parameter example.

Run **lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Ceiling.lean** and compare [the axiom report](Ceiling.log). [Lean](Ceiling.lean) checks the parameter obstruction and the independence criterion conditional on the row supports. The identification of the masks, the general counting argument, the support construction and their application to the paper are by hand. No upstream rebuild was run.

[leanMap]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/ShortMaps.lean#L53-L59
[sharp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L42-L46
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/README.md#L50-L59
[map]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/ShortMaps.lean#L35-L47
[digits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Digits.lean#L19-L23
[fixed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/ShortMaps.lean#L101-L136
[families]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/MoreDerivatives.lean#L23-L28
[disjoint]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/MoreDerivatives.lean#L37-L54
[parameters]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L50-L53
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L20-L22
[cancel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/MoreDerivatives.lean#L87-L150
[det]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee/Good.lean#L147-L166
[iterate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L74-L87
[output]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/tex/referee.tex#L58-L62
[ref]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Referee.lean#L25-L57
[merge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Digest.lean#L46-L54
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Splitting/FromDigests.lean#L17-L25
[normal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/NormalForm.lean#L62-L94
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/Main.lean#L37-L73
