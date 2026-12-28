# A balanced language on unconditioned inputs

[The header calculation](README.md) shows why the original language has a very good constant predictor on uniformly random inputs. Here is a separate consequence of the same proof. It keeps the uniform input distribution and changes the language. The construction makes no choices of hard widths or nonuniform advice.

**Claim.** There is a single language in P, balanced at every positive length, and a constant $\gamma>0$ with the following property. For every fixed $0<\alpha\le1$, all sufficiently large $n$ and at most $n(\log_2 n)^{\gamma\alpha}$ gates, a Boolean circuit's probability of being correct on a uniform input is at most

$$
\frac12+2^{-n/(\log_2 n)^\alpha}.
$$

The same holds at every fixed quantum gate width, with input-independent advice. The length threshold can depend on the width and $\alpha$. This is an asymptotic deduction from [the predictor theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements.lean#L44-L58), with the same written-proof limits as the header calculation.

## Definition

Reserve one independent input bit $b$. List every power of two $v\le\lfloor(\log_2 n)/4\rfloor$ in increasing order and let $r$ count them. Give each a disjoint block of $3L$ bits, where $L$ is the largest power of two with $3rL\le n-1$. Use that block for the lookup parity with fixed word width $W=2v$ and $t=L/(W2^W)$ lists, without any header. Output $b$ XOR all the block answers. Ignore any unused suffix. If there is no width, no room or any nonintegral list count, just return $b$. Reject the empty string.

For all large lengths $r=\Theta(\log\log n)$ and $L=\Theta(n/r)$. Even the largest $W2^W$ is at most $(\log_2 n)\sqrt n$, hence fits. As both factors are powers of two, every list count is a positive power of two. Computing all the lookups by scans is polynomial time. Flipping $b$ exchanges the yes and no inputs.

## Proof

Fix $\alpha$ and apply the predictor theorem with $K=3$ and $p'=\lfloor(\log_2 n)^{\alpha/3}\rfloor$. Its parameters $d,v$ satisfy $(p')^\delta\le d\le v\le p'$ for a constant $\delta>0$ independent of $\alpha$ and the fixed gate width. Eventually this $v$ occurs in the list. Fix every bit outside its block arbitrarily. This just fixes a sign on the desired answer. The restricted circuit still has at most its original number of gates.

The chosen block has $P=L/(2v)$ positions. [Inequality (1)](README.md#turning-uniform-addresses-into-a-permutation-test) applies up to $d^3L/16$ gates. This is at least a constant times $n(\log n)^{\alpha\delta}/r$, so $\gamma=\delta/2$ suffices. Also

$$
 P/d\ge L/(2(p')^2)=\Omega\left(\frac{n}{r(\log n)^{2\alpha/3}}\right).
$$

The ratio of this last bound to $n/(\log n)^\alpha$ tends to infinity. Both terms of (1) are eventually at most $2^{-n/(\log_2 n)^\alpha}$. Absolute correlation bounds success above $1/2$ by half that correlation. Averaging over the fixed bits gives the claim. The circuit need not reveal which block made the argument work.
