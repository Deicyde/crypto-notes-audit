# Note 139 · Can a small sorting circuit get most individual bits right?

**No, even on average over the promise.** The [paper][paper] and [Lean relation][task] require the entire sorted array to be correct with probability at least $2/3$ on each legal input. Their proof of [Theorem 1.2][proof] needs that joint success to control a parity. A guarantee on each output bit in isolation would leave a gap in that step. Here is a separate deduction from [Theorem 7.4][predictor] that closes it. We found no defect in either main statement.

Write $M=2^w$ and $n=Mw$. Pick a uniformly random order of the $M$ distinct keys and independent uniform payload words. Let $H$ be the fraction of the $n$ output bits correct in **one run**, including the effects of any measurements. For some $a>0$, at infinitely many widths $w$, every Boolean or quantum circuit of size at most $nw^a$ satisfies

$$
\mathbb E(2H-1)^2 < w^{-a}.
$$

Here the quantum circuit can have any success probability. We use [the paper's gates and advice][wired]. The same argument works for each fixed gate arity with the corresponding widths. In particular a circuit in this size range can beat chance on a random output bit by at most $w^{-a/2}/2$. Even the chance of getting at least two thirds of all bits right at once is less than $9w^{-a}$. This is a statement about **one circuit producing the array**. A circuit asked for a single specified bit could find its word by scanning the keys.

## 1. From global agreement to a prediction at each location

Call a correct bit's sign $+1$ and a wrong bit's sign $-1$. Suppose the displayed bound fails. Check one uniformly chosen output bit by scanning all keys, using $O(n)$ gates. If it was wrong, complement every output bit. Conditional on the whole first output, the expected new mean sign is $(2H-1)^2$. The new circuit therefore has mean sign $\beta\ge w^{-a}$, averaged over inputs, bits and all coins. It reuses the same measured output.

Write $X$ for the payload **in sorted order**. To give each output location the same mean advantage we apply the following random changes before running the new circuit, then undo them on its output.

* Shuffle the input slots uniformly. Replace each key $x$ by $Tx+b$, for a random invertible linear map $T$ specified below and an independent uniform translation $b$.
* Permute the $w$ bit columns of all payload words together. XOR a uniform word into every payload and another independent uniform word into the row whose **new** key is zero.

For each original output location $(j,i)$ let $f(X)$ be its expected correctness sign after these changes. We suppress the location in the notation. The slot shuffle makes the new key order uniform even with $X,T,b$ fixed. The transformed location is uniform, and for uniform $X$ the transformed payload is uniform given all the changes. Thus $|f|\le1$ and $\mathbb E f=\beta$ at **every** location. We next need small variation after splitting the payload. Equal means alone would be insufficient.

## 2. A cheap random relabeling

Each independent step of $T$ chooses $u$ uniformly among the nonzero $w$-bit vectors and $v$ uniformly subject to $v\cdot u=0$. It maps $x$ to $x+u(v\cdot x)$ over the binary field. This operation is its own inverse and takes $O(w)$ Boolean gates per key for fixed choices. Consider its action on any nonconstant coloring of the nonzero vectors, with any color set.

* The probability of keeping the same coloring is at most $3/4$. Fix differently colored $x,y$. For every nonzero $z$, at least one of $x+z,y+z$ joins points of different colors. Each such direction arises from at most two choices of $z$. For any qualifying direction, a corresponding pair of distinct nonzero points is exchanged with probability $1/2$ because neither lies in the span of the direction.
* The probability of reaching a particular **different** coloring is at most $2/(M-1)$. Let $D$ be the $L>0$ points of disagreement. Each must move to another disagreement since the move is an involution. Following one point leaves at most $L$ possible directions. Also $v\cdot x=1$ must hold at each $x\in D$. Over all $M$ normals, the sum of squares of $\sum_{x\in D}(-1)^{v\cdot x}$ is $ML$ by orthogonality. At most $M/L$ normals give the required value $-L$. Dividing the resulting bound by $(M-1)M/2$ proves the claim.

For a fixed target, its mass after another step is at most $3/4$ times its present mass plus $2/(M-1)$. After $r$ steps it is at most $(3/4)^r+8/(M-1)$. Take $r=\lceil 100\log_2 w\rceil$. For large $w$ this is at most $w^{-20}$. We only need a bound on the largest atom.

## 3. The split removes exceptional inputs

Use normalized Fourier coefficients $\widehat f(S)=\mathbb E_X f(X)(-1)^{S\cdot X}$, viewing a mask $S$ as a coloring of the rows by $w$-bit vectors. Fix the image $\ell$ of $j$ and the column permutation. Because $b$ was uniform, the change of row labels still sends $j+x$ to $\ell+Tx$ with the original law of $T$. For those fixed choices, let $g$ be the mean sign at the transformed location as a function of the transformed sorted array, averaging over uniform slot order and the circuit's own randomness. It is independent of $T$.

The two word shifts kill a coefficient unless the transformed row masks sum to zero and the mask at label zero vanishes. In particular every nonzero mask constant away from $j$ is killed. Indeed, $M$ is even, so the exceptional row must agree with the others for the sum to be zero. The second shift then forces the common value to vanish.

For every other nonzero mask the transformed mask has atom probabilities at most $w^{-20}$ by Section 2. Its surviving coefficient is an average of $\widehat g$ on those images with possible deletions. Cauchy–Schwarz and $\sum_S\widehat g(S)^2=\mathbb E g^2\le1$ bound its magnitude by $w^{-10}$. This holds for each conditioning and hence for $\widehat f(S)$.

Now split the original **unsorted** payload by XOR into a uniform array and its complement relative to the input. In sorted order these are $Y$ and $X+Y$ with $Y$ uniform. Run the transformed circuit independently on both, with fresh random choices and separate advice states. XOR the answers. At the selected bit the mean correctness sign conditional on $X$ becomes

$$h(X)=\mathbb E_Y f(Y)f(X+Y).$$

Its Fourier coefficients are $\widehat f(S)^2$ by substitution. Consequently $\mathbb E h=\beta^2$ and

$$
\operatorname{Var}(h)=\sum_{S\ne0}\widehat f(S)^4\le w^{-20}\sum_S\widehat f(S)^2\le w^{-20}.
$$

So the fraction of $X$ with $h(X)<\beta^2/2$ is at most $4w^{-20+4a}$ for this bit. Different bits may have different exceptional sets.

## 4. Pay for the remaining errors

Take $a=\min(1/8,\delta/4)$ with $\delta$ from [Theorem 7.4][paper7]. For its arbitrarily large $w$ and $w^\delta\le d\le w$, a predictor with at most $nd^3$ gates must have mean correlation below $2^{-M/d}$.

Take an odd number of independent splits of order $w^{4a}\log w$ with a sufficiently large constant and take majorities for all output bits separately. At each nonexceptional input for each bit, the usual independent bounded-variable tail estimate gives error at most $\exp(-R\beta^4/8)$ for $R$ splits. Choose $R$ to make this at most $w^{-7}$. Including exceptional inputs, each bit has mean error at most $w^{-6}$ for large $w$. No independence between different output bits is used.

With probability at least $1/2$ there are at most $L=\lfloor n/w^5\rfloor$ errors by Markov's inequality. There are at most $(n+1)^L$ such error masks by listing their positions with padding. Thus some **fixed** XOR correction makes all outputs right with probability at least $1/(2(n+1)^L)$. Its negative base-two logarithm is $O(M/w^3)=o(M/d)$. Fix all remaining external classical random choices by averaging this whole-array success. Quantum measurements remain random.

Use the [original padded labels and reindexing][proof]. The sorting circuit sees those keys and the payload, but never the independent uniform array used to test the final inner product. For fixed keys, payload and measured array, averaging the parity sign over this last array gives one for a correct whole answer and zero for any error. Thus [mean correlation][correlation] equals whole-array success, exceeding $2^{-M/d}$.

All shuffles, column permutations and output reorderings are fixed wiring. The special label test costs $O(w)$ per slot, and the shears cost $O(w\log w)$ per slot. Counting classical gates for output processing, including binary counters for majorities, the total is $O(nw^{5a}\log^2 w)$, eventually below $nd^3$ since $5a<3\delta$. The combined circuit uses one fixed tensor product of its separate advice states. For fixed-register unitary circuits one can copy computational-basis input bits, compute the classical postprocessing reversibly with fresh ancillas and retain all work registers, with constant gate overhead and arity enlarged to at least three. The [original bound][native] permits this fixed change of arity. This contradicts the predictor bound.

## Reproduction and limits

Run `sh replay.sh` here with Lean 4.34.1 through Elan and Python 3.10 or later. It checks [22 axiom reports](expected.log) and the [finite tests](expected-python.log).

* [Shear.lean](Shear.lean) verifies the involution, paired disagreements, two-translate count and the second-moment estimate under an explicit orthogonality hypothesis.
* [Walk.lean](Walk.lean) solves the integer walk recurrence, checks the two shift constraints per column and bounds the off-diagonal count.
* [Split.lean](Split.lean) proves the transform of the split under explicit permutation and character laws, the fourth-moment estimate, squared margin identity and counting steps. The proofs use integer sums. The same finite identities apply to real sums in the written argument.
* [check.py](check.py) exhausts 35,010 nonconstant colorings across three small cases, checks all eight output bits for a four-row circuit on all 256 payloads, and verifies exact parity cancellation.

The argument on the actual circuits, the Fourier and probability bounds on the cube, and the asymptotic deduction from the pinned predictor theorem are written proofs. The Lean files use Std and do not import or rebuild the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L11-L17
[task]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L36-L42
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Sorting.lean#L25-L59
[predictor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements.lean#L44-L58
[wired]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Wires.lean#L67-L82
[paper7]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/statements.tex#L19-L29
[correlation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L82-L92
[native]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Main.lean#L30-L48
