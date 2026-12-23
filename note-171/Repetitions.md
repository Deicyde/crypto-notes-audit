# Note 171 — when one literal may be used twice

**A proof convention changes the finite probability, in the safe direction for both lower bounds.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/search.tex#L9-L17) allows any parentheses and says an input clause can be a line. The [shared Lean definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L52-L60) explicitly permits any order **and repetitions** in such a line. Compare with a stricter reading that permits any order and parentheses but requires each input literal to occur once. This is a comparison of conventions. The paper does not explicitly demand the stricter one.

Reordering sampled rows while keeping the Lean hypothesis rule fixed preserves the event exactly. Changing which lines count as hypotheses can change it even on the very same draw. The probability law on the input is unchanged throughout.

## A 27-symbol refutation

Let $D(P,Q)=((P\lor P)\lor Q)$. Use one fixed system with these three schematic rules.

1. From $D(p,q),D(p,\neg q),D(\neg p,q),D(\neg p,\neg q)$ infer $0$.
2. From $D(p,q),D(\neg p,q)$ infer $q$.
3. From $p,\neg p$ infer $0$.

These rules are sound by the Boolean truth table. A [finite list of sound rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L64-L87) suffices. Neither the [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/search.tex#L13-L17) nor [Theorem 1.1 in Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L13-L20) requires completeness.

Take $n=k=2$, $m=8$ and $a=5,c=d=1$. Both endpoints of the clause-count range equal 8. Each [independent draw](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/RandomCNF.lean#L12-L24) has two orders for each of four equally likely sign patterns. Each sign pattern excludes exactly one of the four assignments. Thus unsatisfiability is exactly the event that all four occur.

On this event the four premises of rule 1 are allowed as hypotheses in Lean. Each has **three literal occurrences on two distinct variables**, though each input row has just two occurrences. Their [symbol counts](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L33-L37) are $5,6,7,8$, plus one for $0$, totaling $27\le 2^5$. Their [depths](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeDepth.lean#L21-L41) are all one and the final zero has depth zero, as required by [the theorem's depth test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Definitions.lean#L16-L20).

With strict hypotheses, no rule can fire first at any width $k\ge2$ on distinct variables. Rules 1 and 2 require a repeated disjunct even after arbitrary substitutions. Rule 3 needs a premise with outermost negation, whereas every available hypothesis is a disjunction. Thus the probability of **unsatisfiability and no refutation within the specified size and depth** is zero in Lean and

$$
\frac{4^8-4\cdot3^8+6\cdot2^8-4}{4^8}
=\frac{5103}{8192}
$$

under the stricter convention. This counts the same ordered sample space, since each sequence of signs has exactly $2^8$ choices of orders.

## The same system at growing widths

Use $k(n)=\max(2,\lfloor\log_2 n\rfloor)$ for positive $n$, $m(n)=\max(2^{k(n)}n,n^2)$, defining both functions arbitrarily at zero. This gives the example at $n=2$. For $n\ge4$, $m=n^2$ and $1\le n/2^k<2\le\log_2 n$. These functions meet the asymptotic hypotheses with the same $a,c,d$.

Consider the positive-probability event that the first $2^k$ draws are all signings of one fixed $k$-variable support in a prescribed sequence, allowing any order within rows. Its probability is $(2^k\binom nk)^{-2^k}$. The remaining draws are unrestricted. Encode each signed row by nesting $D$ on its first literal and the encoded suffix, ending with the final literal. This repeats each literal except the last, as Lean permits. Apply rule 2 to pairs differing in their first sign, successively removing the first variable. Rule 3 finishes the two remaining opposite literals. There are $1+\sum_{j=1}^k2^j=2^{k+1}-1$ lines, each of depth at most one and size at most $6k-4$. This is within the $n^5$ budget for large $n$.

The two probabilities therefore differ at every sufficiently large order. The difference tends to zero. Every strict proof is a Lean proof, so the stricter no-short-refutation event contains the formal one, whose probability tends to one. The same inclusion transfers the deterministic lower bound. This construction does not meet a fixed overlap bound as $k$ grows.

## Reproduction

See the [replay guide](README.md#reproduction). [Repetitions.lean](Repetitions.lean) verifies the three rules, the five-line refutation when all signs are present, its exact cost and depths, and impossibility for a hypothesis predicate requiring at least two disjuncts with no duplicates. The [Lean log](Repetitions.log) records the axioms. The [Python checker](duplication.py) counts the draws exactly and tests the elimination construction through width 12. See the [finite results](duplication.log). The growing-width argument above is a written proof.
