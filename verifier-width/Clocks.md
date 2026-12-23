# Note 165 · When the answer itself forces the full time width

For each fixed integer $d\ge2$ there is an elementary source machine whose minimum verifier multiplier is **exactly $d$**, in either [Lean interface](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L64). This lower bound uses just the answers required at power-of-two deadlines. The same minimum holds when arguments must fit, as in the [paper's model](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L5-L25). This complements the [exceptional example](Deadlines.md) in which the separate-array length instruction is decisive.

## A source that waits

Use source words of $d\lambda$ bits, $\lambda=\lfloor\log_2 n\rfloor+1$. A deterministic program ignores data values and sets a counter to $J=\lfloor n^d/4\rfloor$. It initializes the counter to 1, multiplies by $n$ exactly $d$ times, loads 4, divides, then loads 1. This costs $d+4$ instructions in memory. In the library add one initial length instruction. Each iteration decrements the counter, branches to success at zero, and otherwise branches back. Use a register that stays zero for the unconditional branch. The loop takes $3J-1$ steps. The first acceptance times are therefore

| Convention | First acceptance |
|---|---:|
| [Memory, uncharged final instruction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions/InMemory.lean#L90-L97) | $3J+d+3$ |
| [Memory, charged final instruction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/model.tex#L14-L19) | $3J+d+4$ |
| [Library, print 1 then fall off the end](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L43-L52) | $3J+d+5$ |

For large $n$ these times are strictly between $n^d/2$ and $n^d$.

## Two permitted times suffice

Let $T_0=1$, $T_{i+1}=2^{T_i}$ and take $L=2^h$ for unbounded integers $h$. Put $j=\lfloor T_{L-1}/d\rfloor$, $n=2^j$, $t_0=2^{dj-1}$ and $t_1=2^{dj}$. For large $h$ both times are admissible and in $(T_{L-1},T_L]$. Indeed $T_{L-1}-d\le dj-1$ and $dj\le T_{L-1}$. Both log-star values equal $L$.

Suppose the verifier multiplier $c$ is less than $d$. Its address count is $W=2^{c(j+1)}$. For large $h$, $j\ge d+h$, so
$$
 dj-1-h\ \ge\ (d-1)(j+1)\ \ge\ c(j+1).
$$
Hence both deadlines are multiples of $WL$. Each certificate length $m_i=Ct_i/L$ is a multiple of $W$, at least $W$ if $C\ge1$. The [identical observations argument](Deadlines.md#what-can-be-observed) applies to both interfaces, including $C=0$. The answers must agree, even though the clock accepts only at the later deadline. The lower bound therefore already holds if the paper's restriction on deadlines is restored.

For $c=d$ the verifier can compute the appropriate threshold from $n$ in $O_d(1)$ steps, compare the actual deadline against it, and ignore the remaining arguments. Take $C=1$, so $1\le m\le t$. Both $n+n^d+3$ and $3J+d+5$ are below $2^{d\lambda}$. For $d=2$ check $n=2,3$ directly and use $(n+1)^2-n^2=2n+1$ thereafter. For $d\ge3$, $(n+1)^d-n^d\ge dn^{d-1}>\max(n+3,d+5)$. This proves the upper bound even with all arguments required to fit.

## A small concrete collision

For $n=16,d=2,c=C=1$ the verifier has $W=32$ addresses. At times 128 and 256 the certificates contain 32 and 64 words. In the library the input lengths 51 and 83 both read as 19, both time words read as 0 and the verifier can see only the first 14 certificate words. In memory it sees 16 certificate words and the same set of test names. The original thresholds are 197, 198 and 199. The collision persists for any other fixed certificate constant by divisibility.

Run `python3 -B deadlines.py` and compare [deadlines.log](deadlines.log). The independent interpreter checks 139 clock pairs. The integer tests also check 119,890 choices of parameters for the endpoint argument in [Deadlines.md](Deadlines.md), including zero certificate constants and eight triples near a change of log-star level. The finite tests support the hand proofs above.
