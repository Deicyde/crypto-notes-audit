# Note 14 · The overlap behind the estimate of missing cases

**Nine of 88 documents report more items in both reviews than the first review listed.** For example, [RFC 8452](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L43) has two items on the first list, four on the second and three in both. In the [TLS row](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L63), the first list contains 103 items and the table records 119 in both.

[Anthropic estimates that 80 to 170 items remain unaccounted for](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/SOUNDNESS.md#L5). The [method description](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/SOUNDNESS.md#L109-L111) attributes the lower end to overlap between the reviews, and the upper end to deliberately removed items. The table supports the published sums. It does not explain how a match was counted when the two lists had different levels of detail. That prevents an independent reconstruction of the lower estimate from these records alone.

## Clause counts

For two lists of distinct items counted in the same units, each item common to both has to appear in each list. The overlap cannot exceed the shorter list. The following rows exceed that bound.

| Document | First | Second | Reported in both | Excess over smaller list |
|---|---:|---:|---:|---:|
| [RFC 8017](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L36) | 10 | 30 | 13 | 3 |
| [RFC 8391](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L40) | 15 | 44 | 20 | 5 |
| [RFC 8452](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L43) | 2 | 4 | 3 | 1 |
| [RFC 9001](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L47) | 26 | 44 | 28 | 2 |
| [RFC 9591](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L60) | 18 | 32 | 19 | 1 |
| [RFC 9846](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L63) | 103 | 168 | 119 | 16 |
| [SEC 1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L69) | 58 | 81 | 59 | 1 |
| [SP 800-208](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L76) | 16 | 36 | 19 | 3 |
| [SP 800-232](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L78) | 19 | 31 | 24 | 5 |
| **Total excess** | | | | **37** |

The authors describe counting items from the second list that also appeared in the first. A single broad first-list entry could cover several narrower second-list entries. That would explain how three out of four second-list entries could match two first-list entries. Such a count would be directional. It could not be used as an ordinary count of distinct items common to both without first reconciling the units.

The [table header](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L1-L5) says that the final five categories count shared items once. Ten documents have fewer entries in those categories combined than on the second list alone. For example, the TLS row ends with 152 items after starting with 168 on the second list. The combined shortfall is 41, and it overlaps with the 37 above. The additional row is [FIPS 186](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/clauses.tsv#L7). The text describes merging 87 entries from the first list. If each second-list entry stayed distinct, merging first-list entries alone could not produce these ten rows.

The aggregate arithmetic balances exactly. The two lists contain 1,616 and 1,776 entries. Subtracting 1,250 recorded matches and 87 merges gives 2,055, equal to the sum of the final five categories. The discrepancy emerges when checking individual documents.

## Sentence counts

The [separate sentence review](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/SOUNDNESS.md#L107) describes 401 missing sentences and 183 groups of corrections after excluding planted groups. All 88 sentence totals reconcile. Seven documents have more correction groups than missing sentences. Three list **zero missing sentences and one correction group** each, namely [FIPS 180](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/sentences.tsv#L4), [RFC 10024](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/sentences.tsv#L12) and [RFC 9861](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/sentences.tsv#L63).

One sentence can contain multiple conditions. The zero-missing rows also need an explanation, such as whether a correction was attributed to a different document from the sentence that led to it. The aggregate tables do not identify those links.

## The random sample used earlier tables

The [authors say they corrected the tables after review](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/SOUNDNESS.md#L96-L103). This matters when reproducing the separate sample of 400 rows. The [drawing code](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/reading.py#L14-L32) allocates 300 entries among documents according to how many rows are marked `defined`. It takes another 100 from rows marked `guidance` or `omitted`.

Using that code’s formula, the [recorded sample weights](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/results/reading.tsv#L1-L401) imply 1,993 eligible rows in the first category and 2,111 in the second. Each document’s rounded weight and draw count give a unique integer size for its first category. Those sizes reproduce all 88 allocations. The tables at the pinned commit contain 2,397 and 1,792 eligible rows respectively. The current allocation changes for 27 documents, independently of the random seed. Nineteen sampled combinations of document, clause and kind have no match in these tables.

The [sample check](historical_sample.py) includes two fresh draws and [lists the 19 rows](historical_sample.log). This is consistent with the disclosed corrections. Repeating the historical draw would require the earlier tables and seed. The sample alone cannot measure coverage of the revised tables.

## What would resolve this

Publish the matching rule, a mapping from both lists to the final items, and the calculation that turns matches into the lower estimate. For the sentence table, identify which sentences and documents each correction covers. The supplied [row-counting utility](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000014-standards/tools/reading.py#L34-L43) reads a third file, `reading.tsv`, so its output does not supply that mapping.

This check establishes a limitation in the published evidence. It cannot establish that the 80–170 estimate is false, supply a corrected interval, or identify a defect in any standard or formal theorem.

## Reproduce

The [Python check](reading_counts.py) reads the two upstream tables, checks every row and all published totals, and lists the exceptions. It needs Python 3.10 or newer and no additional packages. From the audit repository root with [the pinned checkout](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) in `source`, run

```sh
python3 note-014/readings/reading_counts.py source/notes/000014-standards
python3 note-014/readings/historical_sample.py source/notes/000014-standards
```

Compare with the [recorded output](reading_counts.log). The review uses the repository’s aggregate records. It does not repeat the original readings.
