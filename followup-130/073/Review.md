# Note 73 · Shared draws in the short-key receiver

**The formal receiver uses fewer positions per draw and compensates with more draws. Its bound applies to the whole output even though positions for different bits share a term.** The [paper][paper] uses $8s$ draws and $24Ns$ positions per bit per draw, with $s=C\ell$. The [formal layout][layout] uses $8N$ positions per bit. Here $N=2^m$.

For a fixed bit, a draw is [good][good] with probability at least $1/4$. Given such a draw, each independent position hits with probability at least $1/(8N)$. Therefore the chance of missing all $8N$ positions is at most $e^{-1}<1/2$. A fresh draw hits with probability at least $1/8$ overall. [The receiver’s product][product] returns the intended bit as soon as one position hits. Additional hits cause no cancellation because the product of any positive number of copies of a bit equals that bit.

The [formal error lemma][proof] uses $8k$ draws. Since $(7/8)^8<1/2$, the chance of losing any of $M$ bits is at most $M2^{-k}$ by a union bound. Independence between the bits is unnecessary. In the [application][use], $M=2^s$ and $k=2s+2$, so the total allowance is $2^{-s}/4$. The paper instead finds one good draw and allocates enough positions in that draw for all the bits. The correctness argument works with either schedule.

The arithmetic check tests both schedules and the output rule for zero, one and repeated hits.

Run `python3 -B check.py` here for the [independent check](check.py) and compare the [output](check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000073-pke-from-dnf-learning-hardness/tex/hints.tex#L64-L66
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000073-pke-from-dnf-learning-hardness/lean/LearningDnf/SearchForTerm/ShortKey.lean#L44-L56
[good]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000073-pke-from-dnf-learning-hardness/tex/generator.tex#L34-L35
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000073-pke-from-dnf-learning-hardness/lean/LearningDnf/SearchForTerm/ShortKey.lean#L34-L42
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000073-pke-from-dnf-learning-hardness/lean/LearningDnf/SearchForTerm/ShortKey.lean#L89-L107
[use]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000073-pke-from-dnf-learning-hardness/lean/LearningDnf/SearchForTerm/ShortKey.lean#L109-L117
