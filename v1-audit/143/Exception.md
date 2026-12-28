# Note 143 · Can the exceptional inputs account for the agreement?

**Yes for the decomposition, by almost the largest possible amount. No for the actual circuits.** At every length of [Theorem 1.1][main] there is a function with a disjoint rectangle partition satisfying [the formal conditions][definition] whose agreement with a very accurate extractor exceeds one half by about $2^{-\sqrt n}/2$. Every decomposition of that function needs essentially the entire allowed exceptional mass. Yet the proof for circuits with at most $5.23n$ gates gives a much smaller error. This distinction persists after the [partition check](README.md) and the [unique representation check](../../audit-dec27/orbits143/README.md).

## An example meeting the published parameters

Write $E=n/10^9$, $t=\lceil\sqrt n\rceil$, $a=2^{-\sqrt n}$, and $\delta=2^{-3t}$. If the mass of pairs failing the size test in a decomposition is $b$, the [actual averaging argument][average] gives

$$
\Pr[f=g]\le (1-b)(1/2+\delta)+b.
$$

We exhibit $f,g$ with agreement exactly $1/2+p/2$, where $p=\lfloor 2^{2t}a\rfloor/2^{2t}$. Thus **every** decomposition has $b\ge(p-2\delta)/(1-2\delta)$, which is $(1-o(1))a$. At square lengths $p=a$.

Choose two marked bits, one red and one blue. There is an extractor $g$ for entropy $E$ and error $\delta$ which flips on changing either marked bit. To see this, first use the [sample lemma][sample] and [collision estimate][collision] on the remaining $n-2$ bits with
$K=2^{8t}$, sample tolerance $\eta=2^{-3t-2}$ and entropy $E'=E-4t-3$.
Indeed $K\eta^2=2^{2t-4}\ge n-1$ and $K^4/2^{E'}\le\eta$, since $E\ge48t$ throughout the stated range. The resulting function has error at most $2\eta$. XOR it with the two marked bits. Given independent uniform inputs from the two sets, condition on the marked bits in each input separately. On slices of size at least $2^{E'}$ the remaining inputs are still independent and uniform and the marked bits only change the answer by a constant. Smaller slices have combined probability at most $8\cdot2^{E'-E}=2^{-4t}$, so the total error is at most $2\eta+2^{-4t}\le\delta$.

Reserve $2t$ prefix bits and one selector, all red. Divide the remaining bits as evenly as possible between red and blue, including the marks, leaving at least $\lceil E\rceil+1$ free bits per side. Select $\lfloor 2^{2t}a\rfloor$ prefixes. Set $f=g$ on those prefixes and $f=0$ elsewhere. Each prefix is exactly balanced for $g$ by a marked-bit flip. This gives the claimed agreement.

For every fixed prefix and selector make the following partition.

* Outside the selected prefixes use the whole rectangle.
* Inside them, for selector zero fix all red bits, and partition the blue strings by the answer of $g$. Each class is half of the blue strings by the blue flip.
* For selector one reverse the roles of the two colors among the free bits.

Every cell is monochromatic for $f$. Sampling by area gives uniform coverage with unique representations. Exactly mass $p/2$ has a small red side and exactly $p/2$ has a small blue side. This also meets the [two separate hiding bounds][hiding]. Give each view the name of the cell and the opposite color's bits. Changes preserving the two views vary disjoint coordinates within the same product, so [the combination rule][combine] holds and each view determines $f$.

## Can a circuit at the gate bound realize this example?

No. Keep the [published rule and cut][cut]. Put $k=3\cdot2^{2^{18}+250}$ from the [selection radius][radius] and the [region bound][moves], and let

$$
L=\frac{n}{2\cdot10^{13}k}.
$$

The size check in [the transfer to circuits][cut] gives $\sqrt n\ge10^{14}k$, hence $L\ge5\sqrt n$ and $E\ge20000L$. We followed all branches of [the full cut][full] **before** the estimates are rounded down to $\sqrt n$.

1. In the [bottleneck branch][kernel], put $s=\lceil2E\rceil$. The hidden-bit counts are at least $s$ and [at least][other] $n-12s$ respectively. Both are at least $2E$. The [record count][record] bounds the mass of parts below $2^E$ on each side by $2^{1-E}$.
2. Otherwise, the [few fresh arguments case][fresh] has no exceptional modified inputs. In the few-wires branch every modified input is typical. In the compression branch [the saving estimate][saving] and [the density bound][density] give atypical mass at most $2^E e^{-3E}\le e^{-E}$.
3. In both random branches the [actual tail exponent][tail] used in [the choice of regions][luck] is
   $$
   \frac{(2n/10^5)^2}{352k(15n)}=\frac{n}{1.32\cdot10^{13}k}\ge L+4.
   $$
   Each of the two failure probabilities per side is at most $2^{-L}/16$. The same averaging over the **sum** of the two sides chooses common regions with at most $2^{-L}/4$ failure on each side.
4. Going back to the original circuit, [the switch-list count][switch] costs at most $100E$ bits and the modified view at most $n-1000E+1$. Thus the additional small-part probability is at most $2^{1-899E}\le2^{-L}/4$ on either side. The [union over the views][union] now costs at most $2^{-L}$ in all cases.

Consequently any circuit at the stated budget differs from our $f$ on at least $p/2-\delta-2^{-L}/2$ of all inputs, by comparison with $g$. The constant zero circuit differs on exactly $p/2$. The exceptional loss is therefore almost tight for the separately stated decomposition, while the [circuit theorem][proof] has room to spare. No efficient construction of $g$ is claimed.

## Reproduction

Run **python3 -B exception.py** and compare [the log](exception.log). The [script](exception.py) checks all inputs and all simultaneous view changes on reduced partitions of 13 and 16 bits with the actual rounded prefix counts. It checks the exponent margins by integer comparisons at four lengths starting at $2^{524900}$. The small examples only test the partition and agreement identities. The extractor existence and the circuit estimates are mathematical deductions from the linked lemmas, without a new Lean build.

[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/tex/intro.tex#L7-L10
[definition]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Definitions.lean#L42-L67
[average]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L42-L65
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/RandomExtractors.lean#L46-L65
[collision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/RandomExtractors.lean#L111-L121
[hiding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L74-L76
[combine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L69-L72
[cut]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/FromRules.lean#L39-L52
[radius]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Moves/RandomPicture.lean#L64-L71
[moves]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Moves.lean#L76-L81
[full]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/FullCut.lean#L83-L100
[kernel]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Kernel.lean#L19-L34
[other]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Kernel/Bottleneck.lean#L46-L51
[record]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Conversation.lean#L67-L88
[fresh]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/Fresh.lean#L41-L52
[saving]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/Saving.lean#L155-L169
[density]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/FullCut.lean#L47-L79
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Kernel/Concentration.lean#L36-L39
[luck]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/Luck.lean#L26-L59
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Gates/ReadOnce.lean#L144-L175
[union]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Decompositions.lean#L138-L149
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000143-beyond-five-n-gates/lean/FiveNGates/Main.lean#L13-L24
