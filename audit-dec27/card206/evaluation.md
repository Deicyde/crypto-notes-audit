# Exact thresholds for polynomial evaluation codes

Assume choice and write $\mathfrak c=|\mathbb R|=|\mathbb C|$. Fix $\mathbb F=\mathbb R$ or $\mathbb C$, $1\le q<k$ and $0<\rho\le1$. A message gives the $k$ coefficients of a polynomial of degree below $k$. Its codeword consists of the evaluations at $n$ distinct **nonzero** field elements. Let
$$
 s=n-\lfloor\rho n\rfloor
$$
be the fewest coordinates guaranteed correct. Pointwise success means a fixed decoder for each requested symbol and a measurable set of successful tapes of positive measure for each message and admissible received word. The measure may depend on that input. The [source definition][definition] requires one positive lower bound for all such inputs.

For $s\ge k$, write $C(s,k-1,q)$ for the minimum number of blocks of size $k-1$ on $s$ positions needed so that every $q$-subset lies in at least one block. Then **pointwise decoding is possible exactly when**
$$
 s\ge k
 \quad\text{and}\quad
 \mathfrak c\le\aleph_{C(s,k-1,q)-1}.
$$
The cardinal test is used only when $s\ge k$. None of these evaluation codes has the source's uniform success property for $q<k$.

## How the covering number enters

We use the [general criterion](lists.md). For a requested coefficient $j$ and surviving positions $S$, first check whether at most $q$ of the surviving evaluation rows span the functional extracting that coefficient. If they do, that case passes. Otherwise let $h$ be the minimum number of messages with coefficient $j$ equal to one such that every subset of at most $q$ positions in $S$ consists entirely of zeros of at least one of those messages' polynomials. The criterion in this case requires $\mathfrak c\le\aleph_{h-1}$. These tests must hold for all $j$ and all $S$ of size at least $s$. The decoder is not told which positions are correct.

Here is why this reduces to the countable lists in that criterion. Fix $S$ and $j$ and feed the decoder the true values on $S$ and zeros elsewhere. For a subset $T\subseteq S$ of at most $q$ positions and fixed values there, the set of tapes querying only $T$ within $S$ is independent of the other surviving values. On each such tape the answer is fixed too. Take a measurable superset of these tapes of minimum measure, by intersecting measurable supersets approaching the infimum. Any measurable subset of this envelope missing those tapes is null, since it can be removed. Hence measurable success events for distinct answers have pairwise null intersections inside this envelope. Only countably many answers can have a success event meeting it in positive measure. For fixed input the finitely many envelopes cover all tapes, so some list contains the right answer.

Conversely guess $S$ and $T$ with positive probability among all allowed pairs, read $T$ and sample from the corresponding list, giving each listed value positive mass. Return a fixed default if the list is empty. This uses discrete coins, for instance an additional natural number with geometric probabilities indexing an enumeration. For each input some guess uses the actual correct positions and includes the desired answer. This explains why the tests apply to arbitrary corruptions, even though the necessity proof used only zeros outside $S$.

If $s<k$, choose $s$ surviving positions. A nonzero polynomial of degree below $k$ vanishes there, for instance the product of the corresponding linear factors. All its scalar multiples are compatible with the same all-zero received word. At a nonzero coefficient they require uncountably many different answers. The corresponding positive-measure witness events for the same decoder would be disjoint. A probability space admits only countably many such events, since for each positive integer $a$ at most $a$ disjoint events can have measure at least $1/a$. This argument works even with unrestricted queries.

Suppose $s\ge k$. For any $j$, a polynomial with $j$th coefficient one has at most $k-1$ distinct roots. Restrict the zero sets of a witnessing family to any $s$ positions of $S$ and enlarge each to $k-1$ positions there. They must cover all $q$-subsets. Consequently $h\ge C(s,k-1,q)$ whenever the span test fails. This proves sufficiency for every requested coefficient, including those for which some small set already spans the target.

For necessity take exactly $s$ survivors and request the constant coefficient. For any block $T$ of $k-1$ survivors, with evaluation points $a_i$, the polynomial
$$
 p_T(X)=\prod_{i\in T}(1-X/a_i)
$$
has constant coefficient one and vanishes on $T$. Every set of at most $q$ survivors lies in some such block, so no such set can span the constant coefficient. A minimum covering design now supplies exactly $C(s,k-1,q)$ witnessing polynomials. Sets smaller than $q$ are covered by extending them to $q$ positions. Hence $h=C(s,k-1,q)$ for this target. The same failure of the span test rules out uniform success by the [source span argument][span].

## Half the word may change at length $2k$

Take $n=2k$ and $\rho=1/2$, so $s=k$. The blocks of size $k-1$ omit one position each. If at most $q$ positions are omitted across the chosen blocks, a $q$-set containing all of them lies in no block. Conversely $q+1$ distinct omissions suffice. Thus $C(k,k-1,q)=q+1$ and the condition becomes $\mathfrak c\le\aleph_q$.

In fact **any linear code at these parameters** admits pointwise decoding exactly when every $k$ rows are independent and $\mathfrak c\le\aleph_q$. The row condition is the maximum distance separable (MDS) property here. A dependent $k$-set gives a nonzero kernel message, so the argument with the all-zero received word applies.

Assume every $k$ rows are independent. For any surviving set and any requested coordinate, each message with this coordinate one has a nonzero evaluation somewhere among the survivors. From at most $q$ such messages pick one nonzero position per message. The resulting set of positions has size at most $q$ and none of the messages vanishes everywhere on it. Thus $h\ge q+1$ whenever required, which proves sufficiency.

For the reverse implication fix a requested coordinate functional. There is a basis of code rows in which **all $k$ coefficients of that functional are nonzero**. To see this, start with any row basis and coefficient vector $b$. If its support size $t$ is less than $k$, choose $i$ with $b_i\ne0$. Each outside row has coordinates $a$ all nonzero, since replacing any one basis row by it preserves independence. Replace row $i$ by that outside row. The functional's new coefficients are
$$
 b_i/a_i\quad\text{at }i,\qquad b_j-b_i a_j/a_i\quad\text{at }j\ne i.
$$
Every previous zero becomes nonzero. For each other supported $j$, at most one outside row can cancel its coefficient. Two with the same ratio $a_j/a_i$ would be dependent modulo the span of the basis rows other than $i,j$, contradicting independence after a two-row replacement. There are at most $t-1\le k-2$ forbidden choices and $k$ outside rows. A single replacement therefore suffices. This basis argument alone works already at $n\ge2k-1$.

Keep exactly this basis as the survivors. No $q$ rows span the requested functional. Pick $q+1$ distinct basis positions. For each chosen position $i$, prescribe its surviving value to be the reciprocal of the functional's coefficient there and all other surviving values to be zero. The basis gives a unique message, and the requested coordinate is one. Every set of at most $q$ survivors misses some chosen position, so one of these messages vanishes on it. Thus $h=q+1$, proving necessity for every $1\le q<k$.

## An exact family from affine hyperplanes

Let $Q\ge2$ be a prime power, and let $b,q\ge1$ be integers. Put $a=Q^{q-1}b$ and $s=Qa$. Since $2^{q-1}\ge q$, the block size $a$ is at least $q$. We have
$$
 \boxed{C(Q^q b,Q^{q-1}b,q)=Q\frac{Q^q-1}{Q-1}.}
$$

**Upper bound.** Put $b$ distinct positions over each point of the affine space $\mathbb F_Q^q$. The finite field is used only to arrange the positions. The code still evaluates polynomials over the real or complex numbers at distinct nonzero points. For $Q=p^f$, one can take the roots of $X^Q-X$ in a splitting field over $\mathbb F_p$. They form a field since the $Q$th power map is a field homomorphism, and the derivative $-1$ gives $Q$ distinct roots.

For each affine hyperplane use all positions over it as a block. Such a hyperplane is a level set of a nonzero linear functional, so it contains $Q^{q-1}$ points and gives a block of size $a$. The $Q^q-1$ nonzero functionals fall into classes of $Q-1$ scalar multiples, each giving $Q$ parallel hyperplanes. The direction subspace of a hyperplane determines the kernel of its defining functional and hence its scalar class. Every $q$ positions project to at most $q$ points. Subtract one of these points from the others. The resulting at most $q-1$ differences are annihilated by some nonzero functional, so its level set through the chosen point contains all the projected points. This proves the upper bound, even when several positions project to the same point.

**Lower bound.** In any covering, let $\lambda_r$ be the minimum number of blocks containing a given $r$-set, over all $r$-sets of positions. Thus $\lambda_q\ge1$ and $\lambda_0$ is the total number of blocks. Given an $r$-set attaining the minimum, count incidences between its one-position extensions and the blocks containing them. For $0\le r<q$ this gives
$$
 (a-r)\lambda_r\ge(s-r)\lambda_{r+1}.
$$
When $r\ge1$ the ratio $(s-r)/(a-r)=Q+(Q-1)r/(a-r)$ strictly exceeds $Q$. Integrality and positivity give $\lambda_r\ge Q\lambda_{r+1}+1$. Descending to $r=1$ gives $\lambda_1\ge 1+Q+\cdots+Q^{q-1}$. For $q=1$ this just says $\lambda_1\ge1$. The last step, at $r=0$, gives $\lambda_0\ge Q\lambda_1$ and proves equality with the construction.

Now take $n=2Q^q b$, $\rho=1/2$ and $k=Q^{q-1}b+1$. There are at least $s=Q^q b$ correct positions, with $s\ge k$ and $q<k$. Pointwise success holds exactly when
$$
 \mathfrak c\le\aleph_{\,Q(Q^q-1)/(Q-1)-1}.
$$
For $q\ge2$, [Theorem 1.2][length] has the numerical hypothesis $4q\le\rho k$, which here is exactly $Q^{q-1}b+1\ge8q$. This holds for all sufficiently large $b$. The length is $2Q(k-1)$ for this whole family.

For $Q=2$ the index of the cardinal threshold is $2^{q+1}-3$. The same evaluation code with $k=17$, $n=64$ and up to $32$ changes shows the difference between query budgets.

| Queries $q$ | Positions per point $b$ | Minimum blocks | Pointwise success exactly when | $4q\le\rho k$ |
|---|---|---|---|---|
| 2 | 8 | 6 | $\mathfrak c\le\aleph_5$ | Yes |
| 3 | 4 | 14 | $\mathfrak c\le\aleph_{13}$ | No |

For a three-query example meeting the numerical hypothesis take $b=6$, so $k=25$, $n=96$ and the threshold is still $\aleph_{13}$. In all these examples the constant coefficient still prevents a uniform positive success bound.

## Linear length and the size of the continuum

Suppose $\mathfrak c<\aleph_\omega$. Under choice $\mathfrak c=\aleph_t$ for some finite $t\ge1$. For each fixed $0<\rho<1$ and fixed $q\ge1$, take $k>q$ and
$$
 n=\left\lceil\frac{t^{1/q} k}{1-\rho}\right\rceil .
$$
Then $s\ge t^{1/q}k\ge k$. Counting the $q$-subsets in a block gives
$$
 C(s,k-1,q)\ \ge\ \frac{\binom{s}{q}}{\binom{k-1}{q}}
 \ =\ \prod_{i=0}^{q-1}\frac{s-i}{k-1-i}
 \ \ge\ \left(\frac{s}{k-1}\right)^q\ >\ t.
$$
The evaluation codes thus have pointwise success at linear length. The length constant may depend on $t$, $q$ and $\rho$. This extends the [one-query example under the continuum hypothesis][previous].

If $\mathfrak c\ge\aleph_\omega$, every finite-index cardinal threshold in the criterion fails. For any finite linear code, if no allowed surviving query set spans a given target, each such set has a kernel message on which the target is one, by [linear separation][separation]. There are only finitely many query sets. Their messages give a finite $h$, contradicting pointwise success. So pointwise success forces the span condition everywhere. The [source converse][converse] then supplies decoders with a uniform positive bound. The original pointwise decoders themselves need not have a uniform bound.

These are consequences of the alternative success quantifier and the allowance of arbitrary functions of exact replies. The construction makes no computability or joint measurability claim. It does not contradict the [source length theorems][length].

[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Definitions.lean#L20-L49
[span]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L79-L123
[separation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L41-L47
[converse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Codes/Decoders.lean#L149-L174
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000206-real-ldc-superpolynomial-length/lean/RealLDC/Statements.lean#L15-L38
[previous]: ../../v1-audit/206/README.md
