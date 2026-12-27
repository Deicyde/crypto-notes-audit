# Note 145 · A misplaced tensor factor can erase the entire answer

**Finding 78 reaches the scalar estimate in Section 11.3 under a literal concatenation reading. The actual program and Lean proof preserve the positions, so the main theorem survives.** The [previous review](https://github.com/Deicyde/crypto-notes-audit/blob/66bf3be6ee0f88d6ab3328ba21b0f6533af06432/circuit-inputs/TensorOrder.md#L26-L43) left open whether a weight arising from the paper's own predictor could expose the difference. The following example produces one. For a legal permutation the incorrect expression gives weight zero to the correct output, even after rescaling.

## A transition that cannot happen

Use the [paper's level parameters](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/exact.tex#L3-L9) with $j=1$, $b=L^{15}$, $B=Lb$, $M=2^B$, $h=N/L^{12}$ and $E=hb/64$. There are $N/M$ arrays. Let $k=M-1$ be the last index within each array. The [transition $W$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/exact.tex#L68-L80) has at most $2^{\lfloor b/6\rfloor}$ possible cell increments among $2^{B-b+1}$ cells. Pick an index $r\ne k$ from which $W(r,k)=0$. Let $a$ swap $r,k$ in each array.

Let $\omega(\sigma)$ be one exactly when the labels are routable and $\sigma(k)=r$ in every array. Define $\omega'(\tau)=\omega(a\circ\tau^{-1})$ on permutations and zero elsewhere, as in [Section 11.3](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/predictor.tex#L89-L96). When both weights are positive,

$$
\sigma(k)=r,\qquad a(\tau^{-1}(k))=r=a(k),\qquad \tau(k)=k.
$$

Suppose each summand puts all $|J|$ uniform factors first, followed by all $N-|J|$ factors $W$. Every nonzero summand then uses $W$ on the very last record since $|J|\le h<N$. It would have to move from $r$ to $k$. Consequently $\langle\omega,T_{\rm concat}\omega'\rangle=0$.

## The weight comes from a permitted predictor

Take the [minimum admissible length](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/function.tex#L6-L12) $\nu=4Mw$ with $w=128LB$. With $Z_0$ the first mask bit, predict

$$
e_0(s,X,Z)=F_{L,1,\nu}(s,X,Z)\ \oplus\ \bigl([s_k\ne r]\cdot Z_0\bigr).
$$

Its correlation is $2^{-3B}\ge 2^{-\nu/L^{15}}$. Stable adjacent comparisons give $O(M\nu)$ binary gates. For the [one-level argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/recursion.tex#L3-L12) one may take $t=1$ and sufficiently large $K$. Even with the final budget $K=b_t^{c_0}$ for a fixed $c_0>0$, this fixed first level fits for large $t$. No predictor at the other levels under that budget is asserted.

Follow the [four steps of Lemma 11.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/predictor.tex#L14-L28).

1. The event that enough keys are isolated is invariant under renaming key values. The tested key remains uniform, so the conditional correlation stays $2^{-3B}$.
2. Select the first $M$ words of the first block. Condition on their key set being $0,\ldots,M-1$, with all other keys distinct and larger. Fix the other words and their mask bits to zero. This is an allowed conditioning with mean $1/M$, and $Z_0$ stays free. The tested key now equals the destination of record $k$.
3. XOR the $N/M$ independent copies specified by the proof. A failed test in any copy leaves a nonempty XOR of distinct uniform mask bits. Thus the [squared expectation defining the correct guess](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/predictor.tex#L43-L48) is exactly the indicator that all tests pass, for every payload.
4. Choose the identity relabeling. In a [uniform routable permutation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/exact.tex#L31-L39) each successive digit of one record is uniform by the independent stage permutations. Arrays are independent. Thus the mean correlation among routable labels is $M^{-N/M}\ge 2^{-E/32}$. Restricting to routable labels and squaring the success probability gives precisely $\omega$ above.

Indeed $E\ge L^3N/64$ and $B/M\le1$, so for large $L$ the unconditional mean satisfies $\bar\omega\ge 2^{-2LN-BN/M}\ge 2^{-E/4}$. The scalar error under concatenation is therefore at least $2^{-E/2}$, against a claimed upper bound $2^{N-4E}$. The ratio is at least $2^{7E/2-N}$. Multiplying zero by the proposed normalization still gives zero.

## Why the correct formula keeps the exponent

The [program](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/predictor.tex#L79-L85) selects positions. After a permutation $\sigma$, the exceptional records are $\sigma^{-1}(J)$. Their [weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/sums.tex#L49-L59) depend only on cardinality. Thus each summand uses $U$ in its selected slots and $W$ elsewhere.

For a product character nonconstant in $s>0$ slots, let $\eta_i$ be its individual $W$ eigenvalues on those slots. Expanding $U=W+(U-W)$ in place and retaining at most $h$ differences gives multiplier

$$
\left(\prod_{i\ {\rm nonconstant}}\eta_i\right)
\sum_{d=0}^{\min(s,h)}(-1)^d{ s\choose d}.
$$

It vanishes for $s\le h$. Otherwise the sum is $(-1)^h{s-1\choose h}$. Constants have multiplier one. The error is at most $2^N\lambda^h\le2^{N-4E}$ since $\lambda\le2^{-b/16}$. This proves the scalar estimate for the implemented move, including this predictor.

Lean uses [indexed scalar factors](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level/NearlyUniform.lean#L75-L96), [reindexes the shifts together with the records](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level/ThreeMoves.lean#L91-L109) and applies [Fourier mixing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Background/Characters.lean#L71-L81). Its constants differ. Writing $x=b/L^{13}$ and $h_{\rm Lean}=10^5N/L^{13}$, the [exception budget](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level/Equipment.lean#L22-L60) gives $(b/32)h_{\rm Lean}=3125Nx$, covering the [required $2000Nx+N$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level/Equipment.lean#L120-L133). In the [formal error convention](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Sums/Approximate.lean#L14-L17), [weighting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level.lean#L37-L46), [rescaling and ranking](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level.lean#L70-L91) spend $2(518Nx+2N+7+N+5)+4=1036Nx+6N+28$ bits, leaving [at least $Nx+1$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Level.lean#L107-L140).

The [formal correlation theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Statements.lean#L68-L75) covers every positive block count, hence the paper's admissible lengths, with the same $2^{-\nu/L^{15}}$ threshold. If the companion's movement exponent is $\delta$, Lean uses [$\delta/2$ for routing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Recursion.lean#L18-L35) and [one third of that for correlation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Recursion.lean#L47-L64). Combining this with the [paper's wire reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex#L29-L33) permits any $0<c<\delta/18$. Lean's [joint reduction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets.lean#L29-L44) instead takes $c=1/(9C+1)$ for its [level-size constant $C$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Bets/Unpredictable.lean#L20-L29). Both routes use the indexed move to prove the [existential wire theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000145-arbitrary-gates-superlinear-bound/lean/ArbitraryGates/Statements.lean#L29-L33).

## Replay

Run `python3 -B scalar.py | diff -u scalar.log -` here. The [checker](scalar.py) enumerates a four-position predictor example, computes a separate 32-position example by counting, and verifies 4,323 indexed multiplier identities. [Exact results](scalar.log) use small illustrative transitions. The argument at the paper's parameters is analytic. No new Lean build was run.
