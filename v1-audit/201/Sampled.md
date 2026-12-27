# Note 201 · A random sample and its average give different starting points

**The distinction affects a step of the lower-bound proof.** The [overview][overview] and the [comment on Erasure][erasure] describe starting from the distance histogram of a random code and changing the surviving entries by exponentially small fractions. The formal estimate compares the result with a real-valued binomial profile. On a literal reading that starts from a sampled histogram, **no sample can give that estimate by such changes** at the parameters below. Some samples cannot even restore feasibility this way.

The [paper introduces the profile as an average][average]. Its [Proposition 9.1][prop] asserts existence of feasible sequences. The [actual construction][actual] uses binomial weights, and the [formal limit proof][limit] uses existence. That resolves the discrepancy for Theorem 1.1. We found no error in the inequality or in Theorem 1.2.

## A distance bin that no sample can approximate

Use a positive integer $k$ and set $N=8k$, $\delta=1/4$ and rate $R=1/8$, so the target size $M=2^k$ is already an integer. These parameters lie strictly inside the result by the [verified value at a quarter][quarter]. Erasure removes only positive distances below $2k$. The bin at distance $N$ survives.

Multiply this bin by $M$ to count ordered pairs. The exact [binomial reference][binomial] is $t=M^2/2^N=2^{-6k}$. The empirical count $z$ is an even nonnegative integer, since each antipodal pair comes in both orders. Suppose the adjusted count is $y$, with both the fractional change to the observed bin and the relative error to the reference at most $r<1$.

* If $z=0$, the fractional change condition forces $y=0$, violating $|y-t|\le rt$.
* Otherwise $2(1-r)\le z(1-r)\le y\le t(1+r)$. This forces $r\ge(2-t)/(2+t)$, tending to one.

Even if the two tolerances differ, their maximum must satisfy this bound. The adjusted count was allowed to be real throughout. For a uniform subset of $M$ words the expected number of unordered antipodal pairs is $M(M-1)/(2(2^N-1))<2^{-6k-1}$. Thus the zero-bin case alone has probability tending to one.

## What if we only ask to restore feasibility?

For $k\ge2$ take two groups of $2^{k-1}$ words each. In both groups the first $k$ bits range over all strings of even weight. In the next $2k+1$ positions put all zeros in the first group and all ones in the second. Set every remaining bit to zero.

Within a group all distances are at most $k$, so erasure removes every distinct pair there. Between groups the distances are odd and at least $2k+1$. These are the only surviving positive bins, with total mass $M/2$ per word. At degree $N$ the [transform][transform] has coefficient proportional to $\sum_w(-1)^w A_w$. The zeroth entry is fixed at one. If each surviving positive entry changes by a fraction at most $r$ and zero bins stay zero, this sum is at most

$$
 1-(1-r)M/2.
$$

Feasibility forces $r\ge1-2/M$. At length 80, for example, the surviving mass must fall by at least $511/512$. This family rules out a guarantee for every sample even without the pointwise goal. It does not say feasibility alone fails with high probability.

## How to read the construction

A precise description is to begin with the **binomial reference profile**. For a uniformly sampled subset the actual mean positive entry is $(M-1)\binom Nw/(2^N-1)$. This mean is exponentially close to the reference in relative terms at the chosen rate. An individual sample can be far away.

The [companion proof](Counts.md) explains why whole pair counts alone cost less than ten words in the optimum when it is at least 142. The pointwise erasure estimate is a much stronger demand than near-optimal size.

[Lean](PairBounds.lean) checks both tolerance inequalities from the even-count and retained-mass premises. The [dependency log](PairBounds.log) and [replay instructions](Counts.md) cover these proofs as well as the rounding bounds.

Run the [finite test](sampled.py) with Python 3.10 or later and compare the [exact results](sampled.log). It enumerates all unordered pairs in the displayed codes through length 80 and checks the length-16 sampling probability by two counts. The arguments for unbounded lengths are written proofs.

~~~sh
python3 -B sampled.py | diff -u sampled.log -
~~~

[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/README.md#L17-L21
[erasure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Statements.lean#L58-L64
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/erasing.tex#L5-L11
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/lower.tex#L5-L9
[actual]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/lower.tex#L38-L41
[limit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Main.lean#L18-L45
[quarter]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Curve/Value.lean#L142-L147
[binomial]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/lean/DelsarteLimit/Definitions.lean#L72-L76
[transform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000201-delsarte-lp-limit/tex/notation.tex#L3-L13
