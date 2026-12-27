# Note 144 · Does the 1.065 bound hold at every sufficiently large length?

**Yes.** The [paper’s Theorem 5.1][paper] promises one polynomial-time family and a fixed positive $\delta$. At every sufficiently large input length $n$, every circuit using at most $1.065n$ binary AND gates has absolute correlation at most $2^{-\delta n}$ with that family. The [formal statement][statements] preserves those quantifiers. I found no weakening of the result.

There is a real obstacle to applying Lean’s field constructor directly to the [paper’s parameter choice][recipe]. It requires three odd degrees and an extra size inequality. For example, with $\beta=10^{-5}$ the paper assigns $\chi=2j$ at **every** length $n=200000j$. The [formal proof][params] uses a different choice. Both work.

## Independent all-length bounds

The following are sufficient thresholds. No optimality is claimed. Each row passes all seven inequalities in [Theorem 5.3][bound], including the binomial count, with $A=\lfloor1065n/1000\rfloor$. The checks are universal over the indicated intervals.

| Choice | Every $n$ at least | $\delta$ | Field condition checked |
|---|---:|---:|---|
| Paper with $\beta=10^{-5}$ | 100,000,000,000,000 | $1/(2\cdot10^{10})$ | $\lceil q/\chi\rceil<\chi$ |
| Lean | 14,003,000,000,000,000 | $1/10^{10}$ | $m,\chi,e$ odd and $\lceil q/\chi\rceil^2<\chi$ |

Both take $\gamma=2\tau$ and $q=n-2m$. [Schedules.lean](Schedules.lean) checks the length identity before using it, so truncated subtraction cannot silently discard bits.

* **Paper.** Take $\chi=\lceil n/10^5\rceil$, $\tau=\lceil n/10^{10}\rceil$, $m=\chi+\lceil\log_2 n\rceil+\tau+1$, $s=\lfloor n/14\rfloor$. The proof computes the *least* $e$ satisfying the rank inequality and shows $e\le14293$. An element generating the degree-$\chi$ field over $\mathbb F_2$ has order at least $\chi$ here. Otherwise it would be a root of a lower-degree polynomial $X^d-1$. The paper relies on a cited field-construction algorithm.
* **Lean.** Take $\tau=\lfloor n/1400300000\rfloor$, $\chi=10000\tau+1$, $m=\chi+2\tau$, $s=10^8\tau$ and $e=20021$. The proof covers every remainder in this division. It checks the parity conditions, bounds $\lceil q/\chi\rceil$ by $300000$ and proves the strict square inequality. In both rows $n+3D\le D\tau$ for $D=1/\delta$. Thus $6\cdot2^{-\tau}\le 2^{-\delta n}$.

## Why the count is large enough

Write $k=e\chi+s$, $M=q-k$ and $E=k+2(A-q)+1+\xi+\tau$, using [the paper’s $\xi$][bound]. We need $\binom Ms\ge(s+1)2^E$. Lean’s own [entropy argument][entropy] uses $M\ge11s$. That shortcut need not hold in the paper’s schedule.

[Count.lean](Count.lean) instead proves a common integer bound. For $s\ge100000$, $M\ge2s$ and $d=\max(11s-M,0)$ it suffices that $100(E+d)\le483s$. Both rows satisfy this condition. Here is the calculation.

1. The largest coefficient of $(10+x)^{11s}$ occurs at $x^s$, by the ratio of consecutive coefficients. Evaluating at one gives $11^{11s}\le(11s+1)\binom{11s}s10^{10s}$.
2. Removing one row of Pascal’s triangle costs at most a factor of two while $M\ge2s$. Therefore $\binom{11s}s\le2^d\binom Ms$.
3. The exact integer inequality $2^{604}10^{1250}\le11^{1375}$ gives a rate of $604/125=4.832$ bits per $s$. The difference from $4.83$ absorbs both $11s+1$ and $s+1$, since each is at most $2^{\lfloor s/1000\rfloor}$ on this range.

As a separate check, [Remark 5.4][remark] uses even field degrees at $n=2^{20}$. It only requires an instance of Theorem 5.3. [Exact integer arithmetic](example.py) gives $A=1096811$, $M=838458$, $E=317848$ and a binomial count at least $2^{1046}$ times the requirement. The [existence proof][exists] supplies the choices without imposing odd degrees.

## What the specifications allow

The [seven formal hypotheses][conditions] omit explicit positivity tests. [Scope.lean](Scope.lean) proves they force $q,m,\chi,e,s,\gamma,A>0$ and $\chi\le m$. In particular, setting $s=0$ makes the binomial coefficient one while the required count is at least two. The seed and count inequalities are the exponentiated forms of the paper’s [base-two][base] logarithms. The gate and room bounds make their natural-number subtractions exact.

**Only $\tau=0$ is genuinely extra.** Reducing $\tau$ while keeping $\gamma$ and the other parameters fixed preserves all seven inequalities. The check constructs such a zero case at every length in the Lean row. Its conclusion bounds correlation by 6, while absolute correlation is at most 1. This harmless extension cannot account for the exponential guarantee in Theorem 5.1.

## Tracing the conclusion

* [Construction 5.2][sourceconstruction] and its [formalization][construction] use zero-padded slices, the two halves of the key, the field evaluations and a linear identification before taking the trace. [The split lemma][split] identifies a uniform input of exactly $q+2m$ bits with the product distribution. The [proof of Theorem 5.3][apply] tests both signs of the expectation, matching the absolute value in the [correlation definition][defs].
* The [circuit minimum is attained][circuits]. Quantifying over functions of minimum cost at most $A$ covers every circuit in the paper’s budget. The free zero constant can also be made with $1\oplus1$. For integer gate counts the real threshold is exactly the floor used above.
* [The constructor][explicit] obtains fields of odd degree and [searches basis vectors][order] for a suitable element. This uses the square inequality, without requiring a primitive element. The [extension to all lengths][extension] uses zero on lengths failing its test. The [machine definition][polytime] requires a single machine on the whole family. Its [indexed table encoding][encoding] uses polynomial space in $n$ and can be generated in polynomial time from the original bits.
* [The final implication][finish] selects that family before quantifying over lengths and competing functions. It instantiates Theorem 5.3 with the very construction computing the family at that length. The odd-degree restriction therefore leaves no missing residue classes.

## Reproduction and limits

Run `sh replay.sh` in this directory with Lean 4.34.1 via elan and Python 3. The runner builds three local modules using only Std, rejects proof placeholders, and compares the [18 axiom reports](expected.log) and [finite check](example.log) with the recorded results.

These are independent proofs of transcribed integer conditions. The binomial coefficient is defined by Pascal’s recurrence. The comparisons to the original declarations, field algorithms and real-valued estimates are by source inspection and the mathematical argument above. The runner does not rebuild the upstream Mathlib project or reprove the underlying correlation estimate. The [earlier review](../../v1-audit/144/README.md) covers Theorem 1.2.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/average.tex#L3-L7
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Statements.lean#L97-L116
[recipe]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/average-proof.tex#L31-L37
[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Average/Parameters.lean#L40-L112
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/average-proof.tex#L16-L27
[entropy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Average/Parameters.lean#L23-L38
[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/average-proof.tex#L39-L41
[exists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Checks.lean#L43-L62
[conditions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Definitions/Construction.lean#L51-L69
[base]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/intro.tex#L35
[sourceconstruction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/average-proof.tex#L3-L14
[construction]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Definitions/Construction.lean#L16-L47
[split]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Average/Linear.lean#L71-L85
[apply]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Average.lean#L24-L41
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Definitions.lean#L30-L54
[circuits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Circuits.lean#L188-L202
[explicit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Explicit.lean#L72-L90
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Explicit/Arithmetic.lean#L59-L79
[extension]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Explicit.lean#L18-L26
[polytime]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/PolyTime.lean#L7-L25
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L176-L180
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Average.lean#L43-L60
