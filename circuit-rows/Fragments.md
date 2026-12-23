# A stronger probability estimate for Note 177

The [paper's spread lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L45-L61) bounds the probability that a random column misses every request. Its [second moment argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/lean/LargeCoefficients/Adversary/SpreadLemma.lean#L58-L86) spends a factor proportional to the number of requested entries. Here is a self-contained alternative using successively smaller subsets of requests. It applies equally to the two conventions in finding 57. The [application](Copies.md) uses the resulting estimate to strengthen both lower bounds.

The argument is in the spirit of the sunflower and lifting methods [cited by the paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000177-cutting-planes-need-large-coefficients/tex/adversary.tex#L45-L48). No claim of priority is intended.

## A finite lemma

A request specifies one symbol at each of at most $d\ge1$ distinct coordinates, with $q\ge1$ possible symbols at each. Let $\mu$ be any probability distribution on requests. Suppose each fixed set of $j$ coordinate-symbol pairs is contained in a random request with probability at most $\delta^j$. Inconsistent sets of pairs have probability zero.

Let $h\ge1$ be an integer and $s=1+\lfloor\log_2 d\rfloor$. If
$$
64 q\delta (2h+s)\le1,
$$
then a uniform independent symbol at each coordinate satisfies some request in the support except with probability at most $s\,2^{-h}$.

### One attempt

Treat pairs as elements of a finite set. Suppose we currently have a **subprobability** distribution on sets $S$ of size at most $b$, satisfying the same absolute containment bounds. Draw a random subset $X$ by independently including each element with probability $p=64\delta$. The cases $\delta=0$ or an empty request are immediate. For each $S$ in the support choose a smallest-cardinality $T\subseteq S$ such that $X\cup T$ contains some member of the current support. Such a choice exists because $S$ itself works. Break ties deterministically.

The expected mass for which $|T|>b/2$ is at most $4^{-b}$. To see this, write $Y=X\cup T$. Minimality gives $X\cap T=\varnothing$. Whenever $Y$ contains a member of the support, select one such member $W(Y)$ by a fixed rule independent of $X,S$. Necessarily $T\subseteq W(Y)$, since dropping any element of $T$ outside $W(Y)$ would still work. For fixed $Y,T$ the only possible input is $X=Y\setminus T$. Its product probability is that of $Y$ times $((1-p)/p)^{|T|}$. The total mass of possible original $S$ is at most $\delta^{|T|}$. Summing first over candidates inside $W(Y)$, then averaging over $Y$, gives the bound
$$
2^b(\delta/p)^{b/2}=4^{-b}.
$$
Sets $Y$ containing no supported request contribute zero.

### Repeated attempts

Starting at $b=d$, run stages at widths $b,\lfloor b/2\rfloor,\ldots$ until zero. At width $b$ try $\lceil h/b\rceil$ fresh independent subsets. Accept the first for which the mass of oversized $T$ is at most $2^{-b}$. By Markov's inequality a trial fails with probability at most $2^{-b}$. A failed trial leaves the previous distribution unchanged. Even conditional on the entire earlier history, the probability of exhausting this stage is at most $2^{-h}$.

On success discard that oversized mass and replace every other $S$ by its $T$, merging equal sets and **never renormalizing**. Containment bounds persist since $T\subseteq S$. At every stage, each retained set together with the union of previously accepted subsets contains a request from the original support. This follows inductively from the definition of $T$, even when the witnessing member differs from $S$. The total discarded mass over successful stages is at most a finite sum of distinct $2^{-b}$ with $b\ge1$, strictly below one. At width zero some positive mass therefore remains on the empty set, proving success for the union.

The sum of $1/b$ over these positive widths is less than two, since in reverse order they at least double. Thus fewer than $2h+s$ independent trials suffice. Pre-sample $2h+s$ full subsets, using even the failed and unused ones in the final union. Success is increasing under enlarging that union, and the failure probability is at most $s\,2^{-h}$ by the stage bound.

### Returning to actual columns

The union of all pre-sampled trials includes each pair independently with probability $u=1-(1-p)^{2h+s}\le1/q$. It may contain conflicting symbols at a coordinate. Replace its random subset of symbols at one coordinate by **one** uniform symbol, independently of the rest. Condition on every other coordinate. Either a request already succeeds independently of this coordinate, or success means hitting some set of $a$ acceptable symbols here. That uses the fact that each original request specifies at most one symbol at this coordinate. The old success probability in the second case is $1-(1-u)^a\le au\le a/q$, the new one is $a/q$. Repeating at each coordinate proves the lemma for a uniform column.

This is a written proof. [The finite check](fragments.py) tests the counting step with subprobability weights, the conversion to one symbol per coordinate, and the parameters in [the application](Copies.md). Compare [the log](fragments.log).
