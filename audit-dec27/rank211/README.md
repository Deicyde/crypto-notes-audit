# Note 211 · Does a single split satisfy both bounds?

**Yes. A fraction at least $4^{-k}$ of the draws in the construction meet both bounds at once.** For order three this gives at least $1/64$, even for the [family from finding 61](../../v1-audit/211/Lifts.md) in which no record comes from polynomial solutions. The result holds for every family satisfying the formal conditions at the chosen tolerance. Theorem 1.1 survives this test.

The [abstract](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/intro.tex#L1-L3) and [outline](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/idea.tex#L36) describe removing a short sum of products and halving the remaining analytic rank in one round. Both [Proposition 6.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L5-L10) and its [formal version](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L67-L79) bound **two expectations**. Such bounds alone do not guarantee one successful draw. For example, two equally likely pairs of costs $(2,0)$ and $(0,2)$ have both means one, yet neither pair meets both targets of one. This numerical example only tests the inference.

## What the construction guarantees

Write $d=k-1≥1$, $H=2^d$, $r$ for the starting analytic rank, and $A,B$ for the partition rank removed and analytic rank left. Use the [paper’s tolerance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L14-L20) $η=1/(4dH)$. The event in question is

$$
A≤2dHr \qquad\text{and}\qquad B≤r/2 .
$$

The [formal family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Family.lean#L68-L96) keeps a starting zero and truncated polynomial values and derivatives. The proof uses the following facts about this law.

1. Let $ρ$ be the sum of the expected ranks of the $d$ linear systems. The [entropy recurrence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Ranks.lean#L19-L26) starts at [shortfall $r$](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Ranks.lean#L49-L62). At each step the expected rank is at most the current shortfall, which then grows by a factor at most $1+η$. Keep the estimate before [rounding the factor up to two](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L45-L50). Since [the tolerance satisfies](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L22-L34) $2dη≤1$, induction gives
   $$ρ≤d(1+η)^d r≤d(1+2dη)r=d(1+1/(2H))r.$$
2. Write $s$ for the expected Jacobian rank and $t$ for the expected defect. The [triangular structure](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L51-L57) gives $s≥ρ$. The [joint entropy estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Defect.lean#L52-L58) gives
   $$(H-1)(s-ρ)+t≤Hηρ=ρ/(4d).$$
3. Every record in the support [admits a split](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L19-L44) with $A$ bounded by $H-1$ times its Jacobian rank and $B$ bounded by its defect. Consequently $\mathbb E A≤(H-1)s$ and $\mathbb E B≤t$.

Scale the second cost by $4dH$ so the two targets coincide. Since $(H-1)(s-ρ)$ is nonnegative, the joint estimate gives

$$
\begin{aligned}
\mathbb E[A+4dH B]
&≤(H-1)ρ+4dH\big((H-1)(s-ρ)+t\big)\\
&≤(2H-1)ρ≤2dHr\big(1-1/(2H)^2\big).
\end{aligned}
$$

For $r>0$, failing either target makes the combined cost exceed $2dHr$. Markov’s inequality gives success probability at least $1/(2H)^2=4^{-k}$. For $r=0$, the two nonnegative costs vanish on the whole support. This argument can be applied directly to the two pointwise upper bounds in step 3, setting them to zero off the support. Thus the same successful records work for *every* split meeting those upper bounds. Their existence requires no reconstruction of the polynomials from a record.

## Does every draw work?

**No, even with the paper’s actual sampler.** Take $k=3$, $Q≥4^9$ and $F(x,y)=xy$ on the field itself. This is the map associated to the trilinear form $xyz$. Its [analytic rank](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Multilinear/Maps.lean#L75-L92) is $r=-\log_Q((2Q-1)/Q^2)>1/2$, since $(2Q-1)^2<Q^3$.

Write $u$ for the first coordinate of the starting zero and $(x,y)$ for the point reached. The [enlarged system](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/EnlargedSystem.lean#L41-L47) is $(xy,uy)=0$ in variables $x,y$, holding $u$ fixed.

* When $u=x=y=0$, its Jacobian is zero. The [pointwise bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L19-L27) forces the removed map to have partition rank zero. The remainder is $F$ itself, so halving fails.
* Otherwise the Jacobian has rank one. Over the [ring of truncated values and derivatives](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L7-L11), one variable is forced to zero and the other has all $Q^3$ possible lifts of its prescribed constant term. Indeed, a nonzero $u$ forces the second variable to zero. With $u=0$, a nonzero constant term makes its variable a unit and forces the other to zero. Thus the [defect](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/taylor.tex#L23-L28) is zero. The remainder has analytic rank zero, and the removed rank is at most $3<16r$.

This determines success independently of which split satisfying the two pointwise bounds is chosen. It concerns the construction. A different unrestricted split can always take the whole scalar map as the removed part.

To compute the probability, follow the [sweep in the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/family.tex#L23-L40) and its [formal law](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L33-L45). There are $2Q-1$ starting zeros, of which $Q$ have $u=0$. Given such a start, the second polynomial is uniform among the $Q^4$ polynomials of degree below two in each variable. At any fixed evaluation point, $Q^3-1$ **nonzero** polynomials have value zero and force the first polynomial to vanish identically. The zero polynomial leaves the first one free, so its value is zero with probability $1/Q$. Consequently the exact failure probability is

$$
\frac{Q}{2Q-1}\left(\frac{Q^3-1}{Q^4}+\frac{1}{Q^5}\right)
=\frac{Q^4-Q+1}{(2Q-1)Q^4}
\quad\in\quad \left(\frac{1}{2Q},\frac1Q\right).
$$

## Effect on Theorem 1.1

The [actual sampler](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Construction.lean#L87-L123) produces such a family whenever the field has at least $4^{k^2}$ elements. The [degree estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving/Degrees.lean#L46-L62) supplies the extra factor of two in [finding 56](../../statement-comparisons/Grid.md). Restricting the padded map [preserves the initial analytic rank and cannot increase either cost](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Halving.lean#L75-L79).

The [published proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/finish.tex#L5-L15) and [Lean proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L26-L45) use a worst ratio on fixed finite spaces. They only need the two averages. A successful split also suffices in the same argument and gives the same $d2^{d+2}$ bound. For smaller fields the split is made over the extension. The [degree $c=2k^2$ extension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Extension.lean#L42-L54) is large enough even at $q=2$. The [two rank comparisons](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Extension.lean#L72-L109) allow factors $c^{d-1}$ going up and $c$ coming down. Projection uses a left inverse fixing one, as required by the [field descent check](../../v1-audit/211/README.md). We claim no halving guarantee after projecting the remainder back to the small field.

The [translation to forms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Forms/AsMaps.lean#L33-L46) preserves analytic rank and the product count suffices in the required direction. Combining the [constants](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Finish/Repeat.lean#L47-L64) gives both bounds in the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/tex/intro.tex#L21-L27) and [formal statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Statements.lean#L17-L34), with [no extra characteristic restriction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000211-partition-rank-vs-analytic-rank/lean/PartitionRank/Main.lean#L15-L26).

## Reproduction and scope

Use absolute paths, the [pinned revision](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) and Lean 4.34.1.

```sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build Shared.Probability.Events
lake env sh "$AUDIT/audit-dec27/rank211/replay.sh" "$SOURCE"
```

[Joint.lean](Joint.lean) uses the original [probability law and Markov inequality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Probability/Events.lean#L112-L125). It proves the recurrence estimate, weighted bound and simultaneous event, including zero rank, from the hypotheses above. [Branch.lean](Branch.lean) checks the scalar count and strict bounds after clearing denominators. The [runner](replay.sh) compares [nine axiom reports](expected.log). Identifying the hypotheses with the upstream family, the Taylor split, the identification of failing branches, and the consequences for both field ranges are written checks. This replay does not rebuild the tensor proof.
