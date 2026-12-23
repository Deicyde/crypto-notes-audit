# Note 213 · When subset sums still cover the group

The [upstream theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/groups.tex#L3-L7) survives the review. One explanatory sentence drops a condition. Investigating the equality case also gives a stronger guarantee under deletion and a partial answer to the paper's question about three bases.

## What fails in the explanation?

A product can be periodic and cover no point at all. In the one-dimensional space modulo three, choose four copies of the same basis. The product of three factors is already zero, so the fourth kills it too. [The example](Climb.md) shows why the argument requires a nonzero starting product. Both the paper and its Lean proof supply that condition. The same report proves termination of the step-by-step process at the exact number of bases in the overview.

## How many vectors can be lost?

Let $q$ be a positive power of a prime and take $2(q-1)$ generating sets of a finite abelian group of exponent dividing $q$. Keep each occurrence separate, including equal vectors.

* [A proof for finite groups](Mixed.md) gives coverage of every target even after any $q-1$ occurrences are deleted. This allowance is optimal. In the cyclic group of order $q$, removing $q$ of the $2(q-1)$ copies of 1 leaves too few to reach $-1$.
* [A second proof using linear forms](Products.md) shows that a smaller subcollection of a specified size already covers everything. It gives a criterion that also applies to pools without a specified decomposition into bases.

## Do three bases suffice modulo three?

[The characteristic-three refinement](Three.md) proves that they suffice through dimension five. For dimension six the argument asks for 19 vectors outside the zero subspace and three bases only supply 18. This leaves the [question in general dimension](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000213-additive-basis-conjecture-proof/tex/open.tex#L8-L13) unresolved.

[An independent finite calculation](FixedBasis.md) goes further through dimension four. The chosen covering subcollection can include any specified basis in the surviving pool under the displayed subspace bounds. Three bases in these dimensions still cover after any one deletion. The 11-position test in four dimensions accounts for 53,524,680 normalized multisets. A family with one fewer position misses an explicit target.

## Context and scope

These are extensions relative to the pinned note. No priority is claimed. [Keevash](https://arxiv.org/abs/2612.28575) proves the prime-field selection result with $2(p-1)$ bases. [Zhou, version 2](https://hexagonmath.org/2612.03157v2) also gives the prime-field deletion guarantee and a related result for finite abelian groups using $2q+q/p-3$ direct-sum bases. The arguments here use the movement of factors between levels from Note 213. The group result above uses $2(q-1)$ generating sets.

## Reproduction

Run `bash check.sh` in this directory using Bash, Python 3.11 or later, diff and a C++17 compiler such as Clang or GCC. Set `CXX` to the compiler path if needed. No network access is required. The script verifies the package hashes, builds the finite checker with assertions enabled, and compares all four logs byte for byte.

The checks cover small groups, deletion outcomes, subgroup counts, reachable levels, coefficients and the prescribed-basis calculation. Only the last result relies on exhaustive finite computation. The general proofs and the dimension-five result are written mathematics. We have not rebuilt the upstream Lean project or formalized these extensions in Lean.
