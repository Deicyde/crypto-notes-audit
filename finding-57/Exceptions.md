# How far the example reaches in Note 177

**The difference survives the next step of the proof.** On a family of row sets X, every row passes Lean's shifting test and every row fails the paper's test. Both versions of the shifting lemma still hold on these sets. The [paper measures exceptions among all possible rows](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L4-L14), and X is smaller than the allowed exception set.

## Starting from finding 57

The [original six-position check](weighted_rows.py) has 46,658 rows for r = 6. [Original output](weighted_rows.log). With **no** positions fixed, unequal weights work and no nonempty equally weighted subset works. [Lemma 4.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L9-L17) lets the fixed positions depend on the row. Allowing one through five fixed positions gives a different picture.

| Test on these 46,658 rows | Paper passes | Lean passes |
|---|---:|---:|
| Attainment with no positions fixed | 0 | 46,658 |
| Attainment with up to five positions fixed | 46,654 | 46,658 |
| Shifting with up to five positions fixed, label 0 assigned potential 0 | 0 | 46,658 |

The small instance illustrates the predicates. It is too small for the paper's game parameters. Once six positions may be fixed, every row in the original construction attains its score by fixing the whole prefix. To test larger budgets w, we extend the construction so there is always at least one free prefix position.

## A family for every w ≥ 4

Let 2r = LM be the alphabet size and N the number of vertices. Take b = max(6, w+1) active positions followed by N−b extra positions. The [game assumptions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L5-L9) imply b ≤ N and r ≥ 8nw ≥ 48w² ≥ 128b. Give all rows score zero. Number the [labels](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/game.tex#L19-L22) from 0 to 2r−1 so that label 0 is the first copy with potential 0. Call 1 through r low and the remaining r−1 positive labels high.

Number the first six positions by the six pairs from {1,2,3,4}. Use the following prefixes.

* For each position, place a single zero there and low labels everywhere else. For each of the first six positions omit the choice with all other entries 1. This gives b r^(b−1) − 6 ordinary prefixes.
* Take H = r^b − b r^(b−1) + 4 distinct all-high prefixes, for instance the first H in dictionary order. There is room because (r−1)^b ≥ r^b − b r^(b−1) + r^(b−2). To see this, remove the words containing a designated symbol from an r-symbol alphabet. Adding back just the overlap between the first two positions already gives that lower bound.
* For each i in {1,2,3,4}, place a zero on the three pairs containing i and put r+1 everywhere else. These are the four special prefixes.

Append every possible low-label suffix to each prefix. There are S = r^b + 2 prefixes and S r^(N−b) rows in X.

## What Lean permits

Give each special prefix weight 1/2 and every other prefix weight 1. Divide by r^b and choose the suffix uniformly and independently. The [Lean test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadRows.lean#L14-L22) with no fixed positions caps the unnormalized weight of any j prescribed prefix labels by r^(b−j).

* A single prescribed zero has weight r^(b−1) at every position. With two zeros at most one special prefix matches. With one zero and further labels, only low completions or only special prefixes are possible. Their weights are at most r^(b−j) and 1 respectively.
* With low labels only, there are at most (b−j) r^(b−j−1) matches for 1 ≤ j < b and none for j = b. High and low cannot mix.
* With high labels only there are at most (r−1)^(b−j) ordinary matches. Specials add weight at most 2 and require b−j ≥ 3, leaving room for that extra weight.

Thus every row meets the test with the empty choice. This also passes [Lean's shifting test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L13-L15). In [the definition of Shiftable](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L31-L34) take I empty. The only subset C is empty, so choosing t = 1 leaves the whole row unchanged.

## Which rows pass the paper's tests?

**Any attaining choice must fix a prefix zero.** To see why, suppose first that no prefix position is fixed. Even if some suffix positions are fixed, each assignment to the remaining suffix positions has probability exactly r raised to minus their number. The upper bounds sum to one. Conditioning a uniform subset on any suffix therefore gives a uniform prefix subset satisfying the original bounds.

That is impossible. A full prefix has mass at most 1/r^b, so at least r^b prefixes must remain. Retaining t special prefixes allows at most t−2 ordinary deletions. Each pair of retained specials forces a different ordinary deletion because the pair's position has r^(b−1)−1 ordinary zeros and can keep at most ⌊S/r⌋ = r^(b−1) zeros in total. For t = 2, 3 and 4 the required deletions are 1, 3 and 6, exceeding the respective budgets 0, 1 and 2.

Now suppose at least one prefix label is fixed but none is zero. Let m ≥ 1 be the number of free prefix positions. The bound for prescribing all m remaining labels requires at least r^m distinct completions, whatever the suffix does.

* Fixing a low label leaves at most m r^(m−1) < r^m completions since a single zero must occur somewhere free.
* Fixing a high label leaves at most (r−1)^m ordinary completions and at most four special ones. The latter require m ≥ 3. In either case the total is below r^m.

**One zero suffices for attainment.** If the row contains a zero, fix one such position. For positions 1 through 6, take all r^(b−1)−1 ordinary prefixes with that zero and add one special prefix with the same zero. At a later active position use all r^(b−1) ordinary prefixes with that zero. Include all suffixes. Every prescription of j other active labels matches at most r^(b−1−j) selected prefixes. Low prescriptions use only ordinary prefixes, and a prescription containing a zero or high label can match at most the single special prefix.

**That same zero prevents shifting.** The [paper's Lemma 4.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L20-L25) requires a positive downward shift for every nonempty subset of fixed positions. Take just the required zero. Its potential is already 0. No positive shift is legal.

## Why the bounds survive

For the shifting lemma take parameters with M ≥ w(4N+2)^w so that a constant score meets the [range condition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/Shifting.lean#L78-L82). This holds for the [paper's eventual parameter choice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/formula.tex#L4-L10).

| Paper failures | Fraction inside X | Fraction of all (2r)^N rows | Allowed fraction of all rows |
|---|---:|---:|---:|
| Lemma 4.1, attainment | H/S > 127/128 | (H/r^b) 2^(−N) < 2^(−N) | 2^(−w) |
| Lemma 4.2, shifting | 1 | (1 + 2/r^b) 2^(−N) < 2^(1−N) | 2^(1−w) |

For instance w = 4 in the paper's parameter formula gives N = 326. The whole example occupies less than 2^(−325) of the row space. The two exception budgets are 1/16 and 1/8. This resolves the effect of this family on the two intermediate bounds. The [first-leaf example](First-leaf.md) starts from all rows. The [main proof analysis](README.md) follows the bounds through both theorems.

[Exact check](exception_counts.py) · [Output](exception_counts.log)

The check enumerates all nonzero partial assignments occurring on one through five positions of the small prefix and verifies explicit uniform choices for each fixed zero. It checks the counting inequalities and game assumptions at six widths with integer arithmetic. The general argument is given above. The large row sets are never materialized.
