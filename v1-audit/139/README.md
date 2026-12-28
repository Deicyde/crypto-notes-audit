# Note 139 · Can the change in size accounting invalidate the circuit lower bound?

**Result — rejected challenge.** The paper and Lean allow different sums to be halved at a given budget. The [authors disclose the change][disclose]. I tested whether either proof needs a split outside the other proof's scope. In fact **either universal construction rules out both halving claims**. The two extra rounds below pay for translating the representations. This checks an essential step on the way to [Theorem 1.1][main], without assuming that two differently quantified lemmas say the same thing.

## The mismatch is real

Write $K=k^*$, with $d$ bits at each of $2^K$ input positions and a $w$-bit scale. A split takes $2^{k+a}$ sites to $2^k$ sites per piece. Both rules require one list of pieces that works for **all** inputs, to error $2^{-k}$ modulo integers. The [order of quantifiers][split] matters because the proof later chooses the input after seeing the list.

* [Paper][paper] bounds the local variable width, variable arguments and gates separately by $s$, and input arguments by $\rho$. It assumes $A(\rho+w4^k+1)\le s$ and $As2^k\le2^w$. Each of at most $A$ pieces has local bounds $2^{a-1}s$ and $A(\rho+w)$.
* [Lean][lean] bounds total size by $2^{\sigma+1}$, assumes $C(d2^K+w4^k)\le2^\sigma$ and $\sigma+C\le w$, and gives at most $C$ pieces of total size at most $2^\sigma$. A local circuit can read the whole input.

Fix $a=d=\rho=1$, $A=C=2$, $k=6$, $w=32$ and $s=2^{\sigma-k}$, so the starting total budgets agree.

| $K$ | $\sigma$ | Paper | Lean |
|---|---|---|---|
| 28 | 26 | passes | $2(2^{28}+32\cdot4^6)>2^{26}$ |
| 7 | 19 | $2(1+32\cdot4^6+1)>2^{13}$ | passes |

Both rows admit actual nonconstant sums. Embed the seven site bits in the first seven coordinates, use no summed variables, and at each site accept exactly when the scale is 1 and that site's translated input bit is 1. The value is one half times the indicator that the whole embedded block is 1. These examples separate the tests at the stated budgets. They say nothing by themselves about the feasibility of the split.

## Preserving the local read bound

A paper sum with $2^h$ sites gives a Lean sum of total size $s2^h$ by wiring its listed arguments directly. The [variable encoding][strings] is bijective, so summing over that type enumerates every bit string of the specified length once. The extra scale zero in Lean adds only an integer, since every [array count][array] is a finite sum of products of signed integers. The [distance modulo one][mod] ignores it.

In the reverse direction, start with a local Lean budget $s$. A direct listing of every input bit used by the circuit might exceed the paper's read budget. Adapt the paper's [copy check][copy] to the [actual translation action][act]. For the embedding $\beta$ of the $h$ site bits into $K$ position bits, pick one representative $r_j$ for each coset of its image. Add $u=d2^{K-h}$ variable bits per site. Site $a$ checks its copies against just $u$ input arguments,

$$
c(a,j,i)=x_i(r_j+\beta a).
$$

For each original input wire at position $v$, hardwire its unique decomposition $v=r_j+\beta b$ and read the variable $c(a+b,j,i)$. This restores $x_i(v+\beta a)$. The scale is already common to all sites. For each old variable assignment exactly one copy assignment passes all checks. Every other assignment gives product zero. This preserves every count, including at scale zero.

The [two-output encoding][signed] and [binary gates][bits] allow one XNOR and one AND into the enable bit per copy, leaving the sign alone. The new circuit has at most $g=s+2u$ gates, at most $s+u$ variables per site, and at most $2g+2$ variable arguments, counting both possible direct output wires. Thus a paper budget of $(2s+4u+2,u)$ suffices, bounded by $(4s,u)$ whenever $4u+2\le2s$.

## Two ways to test the contradiction

**Lean's universal sum against the paper's rule.** Suppose the printed rule holds for fixed $a,A\ge1$. Choose $n=2^t$ sufficiently large, $R=3t+2$, $r=aR$. Then $r\le n$ and $(2A)^R\le2^{n/2}$. [Lean's universal sum][lv] has $K=3n+r$, $d=2^{19n}$, $w=30n$, all $2^K$ sites and local budget $s=n^3 2^{20n}$. Its copy cost uses $u=d$, so start the printed rule with $4s=2^{20n+R}$ and $\rho=d$.

At round $j<R$ the target site exponent is $k_j=3n+a(R-j-1)$. The local budget is $s_j=2^{20n+R+(a-1)j}$ and reads are bounded by $\rho_j=(2A)^j d$, using $w\le d$. Both prerequisites hold throughout,

$$
A(\rho_j+w4^{k_j}+1)\le A(2^{19n+n/2}+30n4^{4n}+1)\le 2^{20n}\le s_j,
\qquad A s_j2^{k_j}\le A2^{21n+4n}\le 2^{30n}.
$$

At the end $s_R=2^{20n+r}$. The pieces therefore fit Lean's total cap $2^{23n+r}$ at $2^{3n}$ sites. There are at most $A^R<2^n$ of them, respecting Lean's **strict** list bound. Adding errors over the tree gives at most $\sum_{j<R}A^j2^{-3n}\le(2A)^R2^{-3n}\le1/4$. Convert the pieces to Lean. At the input selected by its universal property the difference is exactly one half, [impossible][half] within that error even after the integer shifts.

**The paper's universal sum against Lean's rule.** Suppose Lean's rule holds for fixed natural $a,C$, allowing zero. Write $b$ for a fixed positive integer bounding the polynomial exponent in the [paper construction][pv] ([three suffices eventually][poly]). Take $n=2^t$, $R=bt+2$, $r=aR$, $\sigma=39n+r-2$. Eventually $r\le n$ and $(C+1)^R<2^n$. Here $K=7n+r$, $d=2^{28n}$ and $w=64n$. The starting total cap is $2^{39n+r+bt}=2^{\sigma+R}$. The [iteration lemma][iter] applies since

$$
C(2^{35n+r}+64n4^K)\le2^\sigma,\qquad \sigma+R+C\le64n
$$

for large $n$, using $K\le8n$. Its output at $2^{7n}$ sites has local cap $s=2^{32n+r-2}$ per piece. Copying uses $u=2^{28n+r}\le2^{29n}$. Hence $4u+2\le2s$, the local cost fits $4s=2^{32n+r}$, and the reads fit $2^{32n}$. The paper accepts the list of at most $(C+1)^R$ pieces. Its count identity at every scale yields a half-unit difference in value, contradicting the error bound $(C+1)^R2^{-7n}\le1/4$.

## Why this reaches every large length

The powers of two above only supply a contradiction for each **fixed** pair of halving constants. In the [branch using that contradiction][branch], an inexpensive lookup at any sufficiently large address length would give a pair of constants. The contradiction can choose its own auxiliary size after seeing them. The other branch rules out cheap translations. This yields an eventual bound in the address length, which [feeds the main chain][chain].

For the final input length $N$, [the header][header] is $p=\lfloor\log_2 N/2\rfloor$. Every $N$ in $[4^p,4^{p+1})$ has that header length. The [length reduction][length] uses $2p+3p2^p\le4^p\le N$ eventually, rounds the number of lists down to a power of two, and still covers at least $N/12$ in the measured data bits. The [single decider][time] reads its word width from the input and checks it against the header, bounding the exponentiation even on malformed inputs. The witnesses to failure of halving never become advice to that decider.

## Reproduction and limits

[Copies.lean](Copies.lean) checks the exact sum identity for an arbitrary integer-valued local rule, given a correct representative decomposition, and the local cost arithmetic. I ran it with Lean 4.34.1 and a local Mathlib build. With Mathlib on LEAN_PATH, run the following from the directory containing these files.

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Copies.lean | diff -u Copies.log -
python3 -B budgets.py | diff -u budgets.log -
~~~

[The integer checks](budgets.py) cover the two one-round examples, 378 forward and 2,520 reverse parameter choices, and all three embeddings of one bit into two with all 256 two-row inputs. The [Lean output](Copies.log) and [test output](budgets.log) record the checks. The construction of the wiring, the asymptotic deductions and the dependency review are written arguments. This pass takes each universal proposition as a premise in turn. It does not rebuild the entire proof or establish an equivalence between the one-round rules.

[disclose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/README.md#L51
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/intro.tex#L9-L11
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Sums/ModOne.lean#L56-L60
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/invariant.tex#L5-L25
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Sums/InvariantSums.lean#L19-L36
[strings]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Gates/Strings.lean#L15-L29
[array]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Sums/ArraySums.lean#L21-L25
[mod]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Sums/ModOne.lean#L12-L30
[copy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/invariant.tex#L53-L65
[act]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Sums/Sites.lean#L31-L37
[signed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Definitions.lean#L95-L98
[bits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Bits.lean#L43-L55
[lv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Universal.lean#L133-L144
[half]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Sums/ModOne.lean#L51-L54
[pv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/invariant.tex#L68-L74
[poly]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/tex/invariant.tex#L127-L131
[iter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Diagonalization.lean#L13-L31
[branch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/DataMovement.lean#L36-L58
[chain]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Main.lean#L21-L39
[header]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Language/Parts.lean#L11-L14
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Language.lean#L42-L64
[time]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Language/PolynomialTime.lean#L42-L62
