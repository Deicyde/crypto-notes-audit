# Note 200 · Does explaining each private-coin run suffice?

**A fixed choice of messages can pass the private-coin test and fail the public test. The two tests give exactly the same attainable records and budgets.** This distinction does not weaken [Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/tex/intro.tex#L7-L15) or its [private-coin version](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Statements.lean#L84-L92). One can change the unused entries in the message table without changing a single realized transcript. One can also choose the honest explanation to keep every player's actual coins whenever individually possible.

## Two different quantifiers

The [paper’s tree](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/tex/proof.tex#L1-L5) branches over the possible honest messages at each partial transcript. The speaker is determined before the next message. Control can change before a message, persists thereafter and cannot revise earlier messages. The [formal rule](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Definitions.lean#L26-L46) records the controlled players and a message for **each** history. The [public predicate `Allows`](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Definitions.lean#L50-L66) checks that a controlled speaker chooses a possible message at **every honest history**, including ones that this very rule makes unreachable.

With [private coins](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Definitions.lean#L111-L127), each player starts with a random tape, a single private value used throughout the run. The tapes are independent. The statement asks that **for every supported vector of tapes** there exist supported honest tapes giving the same complete record, meaning both the message list and the final bit. It need not justify entries at histories that never happen.

Consider one player announcing the same fair bit twice, with the second announcement as output. The possible honest records are 00 and 11. Take the rule that controls this player from the start and always supplies 0.

| History | Honest next messages | Table entry | Can the table reach it? |
|---|---|---|---|
| Empty | 0 or 1 | 0 | Yes |
| 0 | 0 | 0 | Yes |
| 1 | 1 | 0 | No |

Every actual record is 00, explained by the honest tape 0. At history 1 the entry violates the public rule. Changing this entry to 1 fixes the entire table. The [checked example](Edges.lean#L149-L193) also shows why an honest explanation need not preserve the law of the tapes. Every explanation must use 0, although the original tape is uniform.

## Equivalence after filling in unused choices

For every deterministic rule A on the private tree with independent finite-support tapes, the following conditions are equivalent.

1. Every supported tape vector has an honest explanation for its complete record under A.
2. There exists a rule B allowed on the public conditional tree with **the same controlled set at every history** and **the same record for every supported tape vector** as A.

The [original conversion](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/PrivateCoins.lean#L18-L42) uses the distribution of the next message conditional on the history. The possible tapes of the current speaker are restricted to those producing the observed message. All other players' possible tapes stay the same. Induction on the history shows that a message is in the conditional support precisely when some complete honest record extends that history by the message. Independence matters here. The set of supported tape vectors is a Cartesian product before and after each such restriction.

For 1 ⇒ 2, keep a proposed message whenever such an honest extension exists. Otherwise at an honest internal node choose any message with an extension. Leave the controlled sets alone. This table depends only on the history. Every choice actually used under A already lies on a supported honest record by condition 1. Thus the replacement preserves the run one message at a time. At a history where the speaker is uncontrolled the table's message is unused.

For 2 ⇒ 1, follow the conditional tree under B. Whenever an uncontrolled player speaks, the actual tape remains compatible with its previous messages, since that player has always been uncontrolled so far. Whenever a controlled player speaks, `Allows` ensures at least one compatible tape remains. At the end choose a tape independently from each remaining set. Their honest run gives the same record. The source proves [this direction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/PrivateCoins.lean#L60-L86). [Our converse and equivalence](Edges.lean#L81-L137) use the original recursive clauses for `Allows` and `run` with a model of supports.

### Which tapes must change?

Fix a supported run and its complete record. Call a player's original tape compatible if **some** supported honest explanation for that record uses it. Start with any one explanation. Keep the actual tape at every compatible coordinate and use the starting explanation at the remaining coordinates. This still gives the same record. At every step the speaker's chosen tape produces exactly the prescribed message on this prefix. The [splicing proof](Records.lean#L36-L69) even allows a different explanation for every coordinate.

Consequently there is a **least set of changes under inclusion**. It consists of all incompatible coordinates, it is contained in the final controlled set, and every honest explanation changes every one of these coordinates. [Lean checks all three properties](Records.lean#L85-L126). The explanatory tapes are chosen after the record is fixed. They supply no extra information during play.

## Why the numerical statements survive

The [main statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Statements.lean#L16-L31) chooses one outcome and a rule with a worst-case limit of 5√(n ln(1/ε)) controlled players and success at least 1−2ε. The [private-coin proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/PrivateCoins.lean#L82-L86) actually takes an allowed rule from that theorem. The source's [probability identity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/PrivateCoins.lean#L44-L58) matches its outcome law to the private run. Conversely our replacement preserves all records pointwise and every controlled set, hence preserves that law and the same limit even at histories of probability zero. The [99% specialization and asymptotic consequence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Main.lean#L38-L52) use the original public statement directly.

For a [finite mixture of legal rules](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Model.lean#L55-L58) one can apply the replacement separately to each component. For a fixed outcome one component has probability at least the mixture average. The order of information matters. The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/tex/intro.tex#L19-L19) expressly permits decisions within a round. The [Lean round](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Definitions.lean#L78-L95) serializes the messages. The [identity for a simultaneous honest draw](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/Model.lean#L43-L53) concerns only the honest process. Nothing above identifies within-round decisions with choices made before the round.

## Reproduction and scope

With elan, Lean 4.34.1, Python 3.10 or later and a checkout containing the pinned Git commit, run from this directory

```sh
sh replay.sh /path/to/crypto-notes
```

The [extractor](extract.py) copies the pinned declarations for the two trees, the rule, the idle rule, `Allows` and `run` unchanged. Its Std adapters use lists for finite-set membership and inclusion, and predicates for distribution supports. The argument never counts list entries. It keeps the entire list unchanged. The [support-only tree](Edges.lean#L1-L39) follows the source [support update](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000200-adaptive-coin-flipping-bound/lean/AdaptiveCoinFlipping/PrivateCoins.lean#L18-L25) on every positive-probability branch. The bridge to the source probability laws is by inspection. This replay does not import Mathlib, reconstruct probability masses in Lean or reprove the main bound.

The [runner](replay.sh) compares [24 axiom reports](expected.log) and the [exact finite calculation](check.log). [The calculation](check.py) covers two players, two messages, private bit probabilities 2/3 and 1/4, all unary Boolean message maps, either second speaker as a function of the first message, and every persistent control table of budget one at the decision nodes. Comparing the full message list covers any fixed output function. Of 22,528 tree/table pairs, 18,400 allowed honest explanations of every realized record and 18,208 passed the public test directly. Completion preserved every qualifying record. All 18,400 conditional transcript laws agreed exactly.
