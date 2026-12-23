# Note 220 · Keeping the losses separate

The [28-system theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Statements.lean#L18-L24) holds with coefficient **$16873/30<563$** by retaining separate error estimates in the construction. A final scalar limit below further reduces this to **$1111/2=555.5$**. These are written deductions using the exchange and averaging arguments in [the first audit](Entropy.md). The optimal coefficient for quantum states remains undetermined.

## Combining the four tests

Keep the [twelve-set layout](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Inequality.lean#L14-L28), $q=4$, $B=\{c,d\}$ and family half-sizes $3,3,4,4$. Let $\epsilon$ be the largest directed penalty term. Weak monotonicity gives $\epsilon\ge0$. For any $\eta>\epsilon$ and $0<e\le1/358$, [exists_setting](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L166-L183) gives a positive repetition count $N$. Write $u=N\eta$. The repeated targets are $Nh(W)$, with $h$ the original entropy table.

[Each family test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/EqualityTest.lean#L198-L208) has exponent at most $(8s_v+8)u$ and disturbance at most $(9s_v+2)e$, since [its tested set has size at most $s_v$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Spares.lean#L83-L86). Use the [same ties and typical projector](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Spares.lean#L174-L193), stopping before enlarging each budget to the maximum family size. The tested sets are disjoint across labels, so [multiplication adds both costs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/EqualityTest.lean#L225-L243). The exponent is at most $(32+32+40+40)u=144u$, and the disturbance at most $(29+29+38+38)e=134e$. [Flattening](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L114-L117) costs $(12+2+3q)e=26e$. Thus the [gluing hypothesis](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L150-L153) holds since $(26+1+134)e\le1/2$.

## Normalization and exchange

Write the normalization cost as $Nh(B)+Lu$ bits. The gluing bound gives $L=2\cdot144+4q=304$. [Normalizing](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Systems/Entropy.lean#L117-L120) subtracts the cost from min-entropy bounds and adds it to max-entropy bounds. The $Nh(B)$ terms cancel in the marginal and agreement estimates. For independence, the two target entropies retain their separate values $Nh(abcd)$ and $Nh(B)$.

| Bound on the normalized state, before dividing by $N$ | Error in units of $u$ | At $L=304$ |
|---|---:|---:|
| [Marginals on both sides](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L190-L206), absolute | $M=L+5q$ | 324 |
| [Original and mirror pair](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L221-L228), upper | $L+7q$ | 332 |
| [Independence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L208-L219), lower | $L+6q$ | 328 |
| [Whole mirror plus glued systems](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Gluing.lean#L91-L97), upper | $L$ | 304 |

The [source applies the mirror identity and the complementary cut](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L245-L259) before rounding these estimates together. A mirror conditional entropy is at most $(L+7q)+M=2L+48$ in these units. A same-side spare gives upper bound $2M=2L+40$ by [the original marginal argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/SecondSample.lean#L66-L84). Weak monotonicity against that spare bounds every exchange conditional below by $-2M$.

In the [exchange calculation](Entropy.md#1-combine-the-last-two-terms-before-replacing-systems), each of the two swaps therefore costs at most $3(2L+48)+3(2L+40)$, or 3912 at $L=304$. The 22 marginal errors and three times the difference of the independence estimates give total loss

$$
22M+2[3(2L+48)+3(2L+40)]+3[(L+24)+L]
=52(L+20)=16848
$$

at $L=304$. Dividing by $N$ and taking $\eta\downarrow\epsilon$ yields $\mathrm{ZY}\ge-16848\epsilon$. [Permutation averaging](Entropy.md#2-average-the-labels-while-controlling-the-change-of-originals) replaces $\epsilon$ by at most $\Delta/30$ at cost $5\Delta/6$. The coefficient is $(16848+25)/30$. As a check, retaining the upstream uniform test exponent $160u$ gives $L=336$ and loss $18512$ before averaging.

## Removing the last rounding

The [proof of the gluing bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Construction.lean#L164-L181) obtains $1/2\le\|R\|_{\mathrm{op}}\|PCG\Omega\|_2$. Raise that inequality directly to the fourth power. The same inverse-norm and collision estimates at lines 171–178 give, for the glued vector $\xi$,

$$
2^{-4}\le 2^{2\cdot144u}\,2^{Nh(B)+3qu}\|\xi\|_2^2 .
$$

Thus $L=300+4/u$ suffices. At fixed $\eta>\epsilon$, take $e\downarrow0$. The [setting condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Spares.lean#L108-L121) forces $2^{-u}\le e^4$, hence $u\to\infty$. For every such choice we have the scalar bound $\mathrm{ZY}\ge-52(320+4/u)\eta$ on the **same input**. Let $e\downarrow0$, then $\eta\downarrow\epsilon$. This gives loss $16640\epsilon$ and coefficient $(16640+25)/30=1111/2$. No convergence of auxiliary states is required. The [independence witness](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy/Penalty.lean#L67-L77) is unchanged because its penalty is zero.
