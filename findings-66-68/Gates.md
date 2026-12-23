# Note 148 · When exactly one third matters

**For two lists of four signs, one query achieves error $1/3$ with arbitrary initial states. With the source's numbered gates, every one-query circuit has error strictly greater than $1/3$, however large the circuit.** Two queries suffice. This is the only power-of-two length at which the two models give different query counts for that error threshold.

There is a broader distinction. At each length from four entries onward, the numbered gates can approach the best one-query error arbitrarily closely but cannot attain it. When the objective is the worst error over **all lengths together**, a single polynomial-time program attains the best possible bound, $101/261$.

## Which algorithms and oracles?

A word of length $k$ asks about a pair of lists with $N=2^k$ signs each. The [oracle table](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L14-L28) uses every string of length $k+1$, with one bit selecting the list. We ask for **one program that works for every oracle whose tables all satisfy the promise**. Its error at length $k$ is the supremum over those oracles and all words of length $k$ of the probability of giving the wrong answer. We count calls to the language oracle. A one-call budget means at most one call.

| Entries per list | Minimum calls at error ≤ 1/3 with arbitrary initial states | Minimum calls at error ≤ 1/3 with numbered gates |
|---:|---:|---:|
| 1 or 2 | 0 | 0 |
| 4 | 1 | 2 |
| Every power of two from 8 onward | 2 | 2 |

The [query model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Queries.lean#L45-L76) allows arbitrary initial states and input-independent unitaries. Its column refers to a solver for the table, as in [the source's query statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L16-L27). The [uniform program model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Efficient.lean#L61-L80) starts in the all-zero state, applies a list of numbered gates and oracle gates, measures, and computes a deterministic classical function of the input and the measured bits. It has no independent source of biased coins. Both upper bounds follow from [the query analysis](Queries.md) and the [small-length witnesses](Forrelation.md#the-domain-and-its-boundary).

For the lower bound, take $k\ge2$ and fix any single word of length $k$. Fix the empty-string oracle bit and fix promised values for every table except the one at address length $k+1$. The [table construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L27-L42) lets the remaining table vary over all promised pairs independently. Each [language gate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Efficient.lean#L99-L105) has one address length specified by the classical code. A gate at another length is a fixed permutation once those other bits are fixed. With no call at length $k+1$, the acceptance probability is constant as the target table varies, so one of the two possible answers incurs error at least $1/2$. The following lower bound allows one call there and arbitrarily many additional gates at other lengths. Hadamards on the answer qubit before and after that call convert the XOR answer into the [enabled phase query](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Queries.lean#L27-L28).

These quantifiers matter. The [definition of relative BQP](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Efficient.lean#L91-L105) permits a program chosen for a particular oracle. Our lower bound does not apply to a program tailored to the [separating oracle](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle.lean#L20-L33). The source proves a constant upper bound and makes no claim that its circuit uses the minimum number of calls.

## What equality would force

For $k\ge2$, use the unnormalized Walsh sum $S=x^\top W y$, $D=N\sqrt N$ and $F=S/D$. The [endpoint constructions and averaging argument](Queries.md#the-best-possible-one-call-error) give the minimum one-call error in the arbitrary-state model as

$$
Y=4\left\lceil\frac{3D}{20}\right\rceil,\qquad
R=4\left\lfloor\frac{D}{400}\right\rfloor,\qquad
e_* = \frac{D+R}{2D+R+Y}.
$$

Here $Y$ and $R$ are the smallest yes sum and largest no sum. Averaging the acceptance probability over the $2N^2$ score-preserving sign transformations in that argument gives an affine function $p(F)$, nonnegative at $F=-1$. The average is a mathematical operation on probabilities. The circuit need not implement it.

Suppose the worst error is at most $e_*$. Then

$$
(D+Y)e_* \ge (D+Y)p(R/D)
=(D+R)p(Y/D)+(Y-R)p(-1)
\ge (D+R)(1-e_*).
$$

The two ends coincide and $Y>R$, forcing $p(-1)=0$, $p(R/D)=e_*$ and $p(Y/D)=1-e_*$. Affineness therefore fixes the average on **every sign pair**, including those outside the promise,

$$
p(S/D)=\frac{D+S}{2D+R+Y}.
$$

## Restrictions imposed by the gates

The [gate numbering](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Efficient.lean#L41-L57) and [matrices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Circuits.lean#L20-L31) give the following exact entries.

| Code | Action |
|---|---|
| 0, 1, 2 | NOT, CNOT and Toffoli, all permutations |
| 3 | Hadamard, with entries $\pm\sqrt2/2$ |
| $4+j$ | Diagonal entries $1,\zeta^j$ where $\zeta=(1+i)\sqrt2/2$ |

[Placing a gate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/Circuits.lean#L52-L55) copies matrix entries or inserts zeros. Invalid wire lists act as the identity. The language oracle is a permutation for every bit table. Thus all amplitudes lie in the ring $\mathbb Z[1/2,\sqrt2,i]$. The [measurement rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions/States.lean#L44-L46) sums squared absolute values. Every probability therefore has the form $a+b\sqrt2$ with $a,b$ dyadic rationals, meaning their denominators are powers of two. The same holds for the average because $2N^2$ is a power of two.

There is a second constraint. In $\mathbb Q(\sqrt2,i)$ let $\sigma$ send $\sqrt2$ to $-\sqrt2$ and fix $i$. This operation commutes with complex conjugation. It sends the Hadamard to its negative and $\zeta$ to $-\zeta$, preserving unitarity gate by gate. So applying $\sigma$ to a circuit probability yields another probability in $[0,1]$. The same is true of each average, even on a table outside the promise.

### Even k, including the four-entry case

Now $D$ is a power of two. The forced value $p(R/D)=e_*$ is rational, so it must be dyadic by irrationality of $\sqrt2$. For $k=2,4,6,8,10$ its reduced values are

$$
\frac13,\quad \frac8{21},\quad \frac{129}{334},\quad
\frac{94}{243},\quad \frac{8273}{21381}.
$$

None is dyadic. In particular, at four entries the exact error threshold itself is impossible.

For even $k\ge12$, let $a=D\bmod 400$ and $b=100Y-60D$. Both are in $[0,400)$, with $5\mid b$ and $5\nmid a$. Multiplying numerator and denominator by 100 gives

$$
e_* = A/B,\qquad A=101D-a,\qquad B=261D+b-a.
$$

As $D\ge2^{18}$ is a power of two and $0<|b-a|<400$, the largest power of two dividing $B$ is at most 256. Its odd part therefore exceeds $(261\cdot 2^{18}-400)/256>104400$. For $A/B$ to be dyadic that odd part must divide $A$, hence also $101B-261A=101b+160a$, a positive integer below 104400. This is impossible.

### Odd k from three onward

Here $D$ is an integer times $\sqrt2$. Negating the first list of a witness for $Y$ gives a sign pair with $S=-Y$. It is outside the promise, but its circuit and average are still defined. Applying $\sigma$ to the forced average yields

$$
\sigma\left(\frac{D-Y}{2D+R+Y}\right)=\frac{D+Y}{2D-R-Y}>1.
$$

The denominator is positive since $R<Y\le D$, and $2Y+R>D$ since $Y\ge3D/5$. This contradicts the second gate constraint. At eight entries the transformed value is $(5+3\sqrt2)/7$.

## Approaching the bound at a fixed length

Run the [exact one-call trial](Queries.md#uniform-oracle-circuits), which accepts with probability $(1+F)/2$. Upon success, accept with probability

$$
\lambda_t=2^{-t}\left\lfloor 2^t\lambda\right\rfloor,\qquad
\lambda=\frac{2D}{2D+R+Y}.
$$

Using $\lambda$ would attain $e_*$. Rounding down increases the error on yes inputs by less than $2^{-t}$ and can only decrease it on no inputs. For each fixed $k\ge2$ this proves that $e_*$ is the infimum, with no minimum.

For an implementation, use $t$ fresh Hadamards and interpret the measured bits plus one as a uniform integer $j$ from 1 to $2^t$. Accept on trial success exactly when

$$
j^2(Y+R)^2\le 4(2^t-j)^2\,2^{3k}.
$$

This is the squared form of $j\le 2^t\lambda$, with both sides nonnegative before squaring. The deterministic output computation finds $Y,R$ by binary search over multiples of four using $25Y^2\ge9D^2$ and $10000R^2\le D^2$, where $D^2=2^{3k}$, and uses binary arithmetic on $O(k+t)$ bits. The [unary encoding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L119-L123) of qubit and gate numbers poses no problem. The circuit has $O(k+t)$ qubits and gates, with each wire number $O(k+t)$. For any fixed precision parameter or $t$ linear in $k$, writing the code and computing the output are [polynomial-time operations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L19-L25). The large integers in the comparison are internal binary work strings.

## One program optimal over all lengths

Write $r=R/D$ and $y=Y/D$. Since $e_*$ tends to $101/261$, no program using at most one query at every length can have a smaller supremum error. To attain this supremum, accept without querying for $k=0,1$, and set $t=3k+9$ for the remaining lengths.

Indeed $5Y>3D$ because $D$ is either irrational or a power of two. Thus $25Y^2-9D^2$ is a positive integer and

$$
y-3/5=\frac{25Y^2-9D^2}{5D(5Y+3D)}\ge\frac{1}{40D^2}.
$$

Using $r\le1/100$ and $y\le1$ gives

$$
\frac{101}{261}-e_*
=\frac{101(y-3/5)+160(1/100-r)}{261(2+r+y)}
\ge\frac{101}{40\cdot261\cdot4D^2}
>\frac{1}{512D^2}=2^{-t}.
$$

The rounding error fits strictly inside this gap at every length. Each individual error is below $101/261$, and the supremum is exactly $101/261$. This bound exceeds $1/3$, so two calls remain necessary for the source's required accuracy across lengths.

## Reproduction

Run `python3 -B gate_ring.py` with Python 3.10 or later. [Code](gate_ring.py) · [output](gate_ring.log). The script checks the gate identities using rational coefficients in the basis $1,\sqrt2,i,i\sqrt2$, tests all bit-answer tables with address lengths zero through three, and checks the impossibility and rounding inequalities for $2\le k\le512$. The proofs for arbitrary circuits and lengths are written arguments. The separate [query checks](Queries.md#reproduction-and-limits) cover the Walsh endpoints, controlled Hadamard and query inequalities.
