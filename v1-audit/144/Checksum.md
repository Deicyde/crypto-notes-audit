# Note 144 · Can the weaker checksum change a test in the tightness proof?

**Yes, by the full number of collisions allowed.** In [Theorem 4.1][statement] the [paper][paper] asks that any $3j$ individual columns of a checksum matrix be independent. [Lean][detect] only requires detection of every nonzero difference in at most $j$ blocks of three bits. For every sufficiently large input length we can choose the key, checksum and mask rule at [Lean's actual sizes][sizes] so that they satisfy **all** the formal tests, but one test has exactly $p-1$ equal digest pairs where the paper's checksum permits none. Here $p=\lceil n^{0.9}\rceil$.

On that test the probability of failure at the polynomial step rises by a factor of $2^{p-2}$. The [formal upper bound][finish] still holds, within a factor of two. The theorem only asks for existence, and the [last implication][main] uses that upper bound. This is a difference in the intermediate witnesses. It does not refute the optimal leading constant $3/2$.

## A checksum with exactly one troublesome direction on the first blocks

Use the prescribed pairing, padding by zero if needed. Each block has inputs $a,b$ and a masked product $g=(a+w_1)(b+w_2)$, over the two-element field. On the first $j+1$ blocks record

* each $b_i$,
* each $a_i+a_{j+1}$ for $1\le i\le j$,
* each $g_i+g_{j+1}$ for $1\le i\le j$.

Append a separate checksum detecting differences in at most $j$ of the remaining blocks. This fits. With $m=\lceil n/2\rceil$, $3j+1+j\log_2(7m+1)<c$ eventually, so [Lean's counting argument][detect] applies to the remaining bits. The first part has kernel consisting of identical triples $(a,0,g)$ repeated $j+1$ times. Thus the combined checksum meets the block condition.

Let $d$ flip the first input in each of those $j+1$ blocks and nothing else. It is the only nonzero direction confined to these blocks that can be missed. Write $\pi x=(b_i+b_{j+1})_{i\le j}$. If the same mask is used at both ends, a miss in direction $d$ is equivalent to

$$
\pi w=\pi x.
$$

Indeed, each product changes by its second masked bit. The uniform mask miss probability is exactly $2^{-j}$, attaining [Lean's estimate][miss]. Conversely, the difference vector includes $j+1$ input flips and at most $j+1$ product flips. Its bit weight is at most $2j+2\le3j$ for $j\ge2$, so the paper's checksum always catches it.

## A legal test where the two ends have the same key

Use $\ell=\lceil1.1\log_2 n\rceil$ and $N=2^\ell$. Take a coordinate $\ell$-flat $E$ outside the special blocks. Label its points by $z\in\mathbb F_2^\ell$. On $E$ and $E+d$ prescribe the same key consisting of the linear and squarefree quadratic monomials in $z$, padded with zeroes. Write $\Phi(z)$ for this list without padding and with a leading one. The two flats form a [test][tests] since different labels have different keys.

This prescription is compatible with the actual quadratic key construction, including its spread on every large flat. Restrict each of the $2rs$ random linear forms to the $(\ell+1)$-space spanned by $E$ and $d$. Fix these restrictions to implement the indicated monomials, using $z_i^2=z_i$, and make every form ignore $d$ there. There is room since $s\gg\ell^2$. This event has probability $2^{-2rs(\ell+1)}$. The [union bound for a bad key][key] is at most

$$
2^{-2(rsh-nh-2r^2s)}.
$$

The exponent in the first probability has magnitude $O(n\log n)$. In the second, $rsh-nh-2r^2s=(3/2+o(1))n^{1.96}$ by the actual sizes. Thus some key meets both requirements and has the [required spread][spread].

## Can this test have exactly $p-1$ misses without spoiling another test?

Yes. The following argument keeps the [formal mask rule][mask] $w=L(1,H,\ldots,H^{p-1})$, with a single binary linear map $L$. Write $y(K)$ for the vector of powers of key $K$, expanded in bits. Any $p$ distinct such vectors are independent by interpolation.

Choose $p-1$ labels $T$ in $E$ containing $B=\lfloor(p-1)/D\rfloor$ disjoint translates of the binary Hamming ball of radius four, where $D=\sum_{i=0}^4\binom\ell i$. Greedy packing works since each previously used point rules out at most $D$ translations and $pD=o(N)$. Fill spare places arbitrarily. A Boolean polynomial of degree at most four vanishing on one such translate vanishes everywhere. Translate to zero and recover coefficients in order of increasing support.

Draw $L$ uniformly conditioned on $\pi L y(K)=0$ at these $p-1$ distinct keys. These are precisely the conditions for misses on $T$, since $\pi x=0$ on $E$. We need to exclude three kinds of trouble.

1. **Extra zeros on the chosen flat.** At any other key of $E$ the projected mask is still uniform by independence of $p$ columns. The probability of any extra zero is at most $N2^{-j}=o(1)$.
2. **Directions using other blocks.** The mask rows outside the special blocks are unaffected by the conditioning. For a direction nonzero there, the separate checksum has miss probability at most $2^{-j}$ on each point with an independent mask. Any $p$ points of any test have distinct keys. The [usual count][mask] bounds the probability of such a test with $p$ misses by $2^{n(\ell+2)+\ell p-jp}=o(1)$. This holds even for the stronger test that uses the first point's mask at both ends, whether or not the two keys agree.
3. **Direction $d$ with many new keys.** Fix $p$ points of any test with $a>B$ keys outside the prescribed $p-1$. The binary relations among the at most $2p-1$ combined columns $y(K)$ have dimension $b\le\log_2(2p)$. Indeed each nonzero relation has weight at least $p+1$. Counting ones over the relation space gives $(p+1)(2^b-1)\le(2p-1)2^{b-1}$. Thus at least $a-b$ new columns are independent modulo the prescribed ones. Their projected masks are still independent and uniform. A union bound now gives at most $2^{n(\ell+2)+\ell p-jB/2}=o(1)$, since $B$ has order $p/\ell^4$ and $jp\ge n^{1.01}$.

One case remains. Suppose $p$ points of another test in direction $d$ all miss and at most $B$ of their keys are new. At most $B-1$ prescribed keys are absent, so one whole translated ball is present.

Parametrize the other test by $x'(\eta)$, affine in $\eta\in\mathbb F_2^\ell$. Its augmented key $(1,H(x'(\eta)))$ equals $A\Phi(\eta)$ because $H$ is quadratic. Write our augmented key on $E$ as $J\Phi(z)$ where $J$ just inserts the padding. The shared ball spans the image of $J$, since vanishing on the ball forces every polynomial of degree at most two to vanish. Both matrices have the same number of columns and $J$ is injective. Hence $A=JU$ for an invertible matrix $U$.

On the shared ball $\Phi(\eta)=U^{-1}\Phi(z)$. Take the linear-coordinate slots on the right to define $\eta(z)$ for all $z$, of degree at most two. The identity $\Phi(\eta(z))=U^{-1}\Phi(z)$ has degree at most four, so it holds everywhere. This gives a bijection of parameters by injectivity. Also $\pi x'(\eta(z))=0$ on the shared ball, since all those keys miss and have zero projected mask. This degree-at-most-two identity extends everywhere too. Thus the other test has precisely the same keys, all with $\pi x'=0$. Once extra zeros are excluded, at most $p-1$ can miss, a contradiction.

Consequently some $L$ satisfies the global mask requirement and the digest has exactly $p-1$ collisions on the chosen test. None of these choices adds gates to [the construction][digest].

## Effect on the last step

On the chosen test, $p-1$ derivative bits are forced to zero. The remaining $N-p+1$ bits are independent and uniform under the [random polynomial][finish] because all the corresponding digest values are distinct. The test fails with probability exactly $2^{p-1-N}$. Under the paper's stronger checksum, all $N$ bits here are independent and either constant is possible, giving $2^{1-N}$. Even the larger probability is below $2^{p-N}$, which [the parameter inequality][sizes] makes sufficient for the union bound over every test.

## Reproduction

Run **python3 -B checksum.py** and compare [the log](checksum.log). The [script](checksum.py) exhausts the small special checksums and all masked differences for $j=2,3$. A separate six-bit model checks all nonzero shifts and all 9,920 qualifying planes in the only direction that can miss. It attains two misses at $p=3$ and 16 constant derivatives out of 64 interpolated output assignments. That reduced model tests the mechanism. It does not meet the asymptotic size conditions. The script also verifies 20 translated quartic interpolation matrices and checks the integer margins at four actual parameter choices from $n=2^{6400}$ through $2^{20000}$. The existence proof is by hand. No upstream Lean rebuild was performed.

[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Statements.lean#L92-L95
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/tight-proof.tex#L31-L49
[detect]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Digest.lean#L43-L62
[miss]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Digest.lean#L64-L97
[sizes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Parameters.lean#L36-L64
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Polynomial.lean#L18-L53
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight.lean#L22-L34
[tests]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Tests.lean#L19-L40
[key]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Key.lean#L82-L94
[spread]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Key.lean#L162-L167
[mask]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Digest.lean#L101-L133
[digest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Tight/Digest.lean#L137-L161
