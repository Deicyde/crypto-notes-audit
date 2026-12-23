# Two decision problems with very little freedom left

These are written extensions of Notes 189 and 191 at [revision a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). Both original undecidability claims survive the review. The additional results below have independent finite checks. No claim of priority is made.

## When do five edges change the answer?

Call an edge branching when it belongs to at least three triangles. For finite abstract simplicial complexes of dimension at most two, [the threshold for deciding contractibility](Branching.md) is sharp.

| Branching edges | Conclusion |
|---|---|
| At most four | For a nonempty complex it suffices to test whether its reduced integral homology vanishes. This test is algorithmic. |
| Exactly five | No algorithm always works, even for pure acyclic two-dimensional inputs. The same five-edge graph can be used every time. |

One must distinguish continuous contraction from successively deleting free faces. At three branching edges a contractible complex can already have no free face. The proof relates these thresholds to the number of generators left after simplifying a presentation of the fundamental group.

The [group argument](Presentations.md) checks the quantifiers and gives a fixed first relator. For a particular choice of the source group, the output group is either trivial or contains every finitely presented group. No finite quotient distinguishes these two cases.

## When can changing one integer be undecidable?

For [two-by-two integer matrices](OneEntry.md) there is one fixed finite set of nonsingular matrices. Adjoin a single matrix with rows $(0,0)$ and $(1,m)$, where $m$ is positive and odd. No algorithm always decides whether some product is zero. Only the last entry varies.

The report separately treats exact membership for rational generators, the number of generators and the language of zero products. On inputs produced by the reduction, each such language is deterministic context-free, yet there is no algorithm deciding which of them are regular.

## Reproduction

Run `bash check.sh` here using Bash, diff and Python 3.11 or later. The full run checks 167,902,380 triangles across two concrete triangulations and needs several hundred megabytes of memory. Run `bash check.sh --quick` to omit those two large examples. Both modes verify the package checksums and compare the applicable logs byte for byte. No network access is needed.

The checks cover explicit constructions, incidence counts, finite groups, short words and transformed matrices. They do not decide arbitrary instances or prove the infinite statements by enumeration. The general reductions and proofs are written arguments using the pinned sources. The tests do not rebuild either full Lean development.
