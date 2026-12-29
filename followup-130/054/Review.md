# Note 54 · Does the correctness claim hold at every leaf at once?

[Lemma 7.2(a)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000054-nash-hardness-from-lpn/tex/spare.tex#L24-L24) promises that with probability at least $1-2^{-N}$ a published program evaluates correctly on all leaves. The [formal proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000054-nash-hardness-from-lpn/lean/NashFromLpn/Boxes/Spare.lean#L117-L123) bounds the probability that two functions differ. It uses function extensionality after fixing a single draw. The conclusion therefore uses one set of successful draws for the entire domain.

The distinction matters when several programs are published together. The [next application](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000054-nash-hardness-from-lpn/lean/NashFromLpn/Boxes/RootStaysShut.lean#L31-L45) ranges over $3N+1$ programs. If all the functions agree with their intended values, the event being bounded cannot occur. Taking a union over the programs costs at most $(3N+1)2^{-N}$. There is no second factor for the number of leaves.

**The bound becomes informative at $N=4$.** At $N=3$ it is $10/8$ and at $N=4$ it is $13/16$. It then decreases because $3N+4<2(3N+1)$ for $N≥1$. The probability estimate holds at the smaller sizes too, where it merely gives a loose upper bound. This written check concerns simultaneous program evaluation only.

[Finite check](check.py) · [Output](check.log)
