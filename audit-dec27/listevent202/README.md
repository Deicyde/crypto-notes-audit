# Note 202 · Does one code work for every list size?

**Yes, for every eligible size at once.** The two apparent missing assumptions also follow from the stated hypotheses. This check found no change to the guarantees of Theorem 1.1 or Proposition 5.1.

## Theorem 1.1

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/intro.tex#L29-L48) asks for a single random code that works for every positive integer $L \le \varepsilon n/60$, and for every positive integer $L$ once $n \ge (120/\varepsilon)^2$. In [Lean](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Statements.lean#L24-L31) the word “or” selects the eligible sizes. [ListEvent.lean](ListEvent.lean) proves that splitting the ranges into two requirements **inside the same probability event** and adding $k<n$ preserves the entire statement in both directions. The probability bound stays $1-2^{-n/15}$. The [proof of Corollary 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/UpperBounds.lean#L90-L96) uses the first range with gap $\eta\varepsilon$.

Positive $k=Rn$ and $0<\varepsilon<1-R$ force $0<k<n$. The [upstream distribution and rate lemmas](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Sanity.lean#L22-L31) then give equal mass to each dimension-$k$ subspace and rate $k/n$. The [distance test](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Definitions.lean#L25-L35) uses $L+1$ distinct words and a strict inequality at every center.

**When does this say anything?** Below $\varepsilon n=60$ the range is empty, as the [paper acknowledges](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/parameters.tex#L12-L17). At or above that cutoff, $L=1$ already forces [minimum relative distance](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Sanity.lean#L52-L70) strictly above $1-R-\varepsilon$. Every sampled code has at least two words. Sizes $L\ge |C|$ impose no further test because there are too few distinct words. The [separate rounding example](../rounding202/README.md) concerns ordinary list decoding with a shrinking gap.

## Proposition 5.1

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/tex/parameters.tex#L35-L40) specifies $q\ge2$. [VolumeBound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/Statements.lean#L97-L101) recovers this from even one [positive-rate code](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/LowerBounds/Codes.lean#L19-L31) among the infinitely many witnesses. The audit proves equivalence after adding this hypothesis explicitly. The [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000202-random-codes-optimal-list-decoding/lean/RandomLinearCodes/LowerBounds.lean#L37-L42) needs only one sufficiently long witness. Requiring $\log_2 L(n)=o(n)$ along all lengths costs nothing here. A list bound given only along the witness lengths can be extended by setting it to one elsewhere, making its logarithm zero there.

## Reproduction and scope

Use absolute checkout paths, the [pinned source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) and Lean 4.34.1.

```sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build RandomLinearCodes.Statements RandomLinearCodes.LowerBounds.Codes
lake env sh "$AUDIT/audit-dec27/listevent202/replay.sh" "$SOURCE"
```

The [runner](replay.sh) checks the [five axiom reports](expected.log). The new Lean proofs cover dimension feasibility, the simultaneous event and the alphabet condition. The boundary cases, subsequence extension and uses of upstream theorems above are source and mathematical checks. This replay does not rebuild the full coding proofs.
