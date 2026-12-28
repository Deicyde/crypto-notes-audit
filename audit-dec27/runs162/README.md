# Note 162 · Which addresses have to be separated for the answer to agree?

**Include register zero if the decision is read from its sign after the run.** A single instruction suffices to show why. Put 1 at address 5 and halt. The set of touched addresses is a singleton, so every prime separates it. The real run rejects. The circular run accepts modulo 5. Both halt at cost one.

This is a test of the connection between two versions of [Theorem 7.1][result]. The [paper][model] includes halting with an explicit answer, so that its [simulation][paper] can keep the answer in control. The [formal model][sign] instead checks register zero externally at halt. Its [actual proof][trie] uses a trie and has no circular memory. **The example breaks a direct combination of these two conventions. Both original statements survive.**

## Exact criterion for every run

Take any map $f$ from integer addresses to integer slots. For the circular machine take $f(a)=a\bmod p$. Let $S$ contain the addresses actually read or written by the instructions of the original run through a given step, including pointer cells and their targets. Suppose $f$ is injective on $S$.

* The two program counters, input positions, total charges and all cells in $S$ agree at that step. This includes indirect operations where the pointer, destination and value might overlap.
* The two external answers disagree **exactly when** $0\notin S$ and the last write to any $a$ with $f(a)=f(0)$ stores a strictly positive value. If no such write occurs, the value is zero. The error can only be a false acceptance.

[Transfer.lean](Transfer.lean) uses the pinned [instructions, costs and step][step]. The circular memory is represented on the original address space by giving all aliases the same value. After an ordinary instruction, broadcast the value at its destination to the other aliases. This preserves equality on each fiber from the all-zero start. There is no extra charge for broadcasting, since it represents one physical write. The identity layout recovers the original step. The proof of `transfer` uses only separation on $S$, and `verdict` adds $0\in S$.

[Last.lean](Last.lean) proves `mismatch`. It computes the last value using the original trace alone. Induction shows that this is exactly the circular value at zero, since each write destination and value agree before broadcasting. When zero is outside $S$, its true value stays at the initial zero. [Example.lean](Example.lean) checks all nonzero signed constant addresses $z$. The single-instruction program decides the empty language in one unit of time on all inputs. The circular sign test accepts precisely for moduli dividing $z$.

To use the paper's vote with this convention, insert zero before applying [Lemma 7.2][lemma]. The paper's $m=3\tau+\kappa$ still works by choosing $\kappa\ge1$, allowed by its definition. To read the sign within the simulated time one can keep a flag updated at writes to slot zero, using the sign already supplied with the new digits. The constant-factor bound and the [space and time conclusions][conclusions] are unchanged.

## One fixed program can realize any finite set of errors among primes above three

Start with $a=0$. For each input bit $b$, replace $a$ by $2a+1+b$. At end of input write $a$ to address $a$ and halt. [words.py](words.py) spells this out in eight instructions with scratch cells $1,2,3$. The end marker is zero. All branches and arithmetic before the final store agree for each modulus above three. If the input has length $n$, the binary expansion of $a+1$ consists of a leading one followed by the input. Thus every $a\ge0$ occurs.

Choose $a$ equal to the product of the desired primes, taking the empty product as one. Every selected prime sends $a$ to zero while keeping the three scratch cells distinct from each other and zero. Each selected prime therefore separates the accessed addresses and gives a false acceptance. Every other prime above three gives the correct answer, even if the final write lands on a scratch cell. The source always rejects, including on the empty string.

## How many separating primes can give the wrong answer?

For a **fixed** program and an original run of logarithmic cost $T$, at most $O(T/\log T)$ separating primes can give an incorrect sign at halt. This order is attainable along a sequence of runs of one fixed program. This counts only the extra errors from the external sign convention.

For the upper bound, every such prime divides some nonzero write address by the exact criterion. Direct destinations contribute a fixed product, counting each nonzero constant address once in absolute value. Each indirect write pays for all the bits of its address in [the cost definition][step]. Consequently the product of all $k$ distinct bad primes is at most $C2^T$ and at least $(k+1)!$. The last half of these factors already give the claimed order.

For the lower bound, take a large even $R$ and the $k$ primes in $(R/2,R]$. Use the fixed 18 instructions in [gaps.py](gaps.py). The five scratch addresses are $1,3,5,7,9$. Start at 9. Read the positive gaps to the successive primes, add each gap to the current address and store one there. The gap decoder starts at one. A zero followed by a bit appends that bit in binary, and a one ends the gap. EOF stops the program, even in an incomplete gap. All indirect stores on every input are above 9, so this program also always rejects.

All addresses used on the selected input are odd and at most $R$. Modulo any selected prime $p$, a nonzero difference with magnitude below $2p$ could only be a multiple of $p$ if it were odd. Thus every selected prime separates the addresses. At the write to $p$ the circular answer becomes positive and stays positive. Each gap $g$ costs $O(1+\log^2(g+1))=O(g)$ to read and decode. The updates and stores cost $O(k\log R)$ total and the gaps sum to at most $R$. Hence $T=O(R+k\log R)$.

For completeness, $k=\Omega(R/\log R)$ follows elementarily. The product of primes up to an integer $b$ is at most $4^b$ by induction. For $b=2j+1$ the primes above $j+1$ divide $\binom{2j+1}{j}\le2^{2j}$, and for even $b>2$ use $b-1$. Now $\binom{R}{R/2}\ge2^R/(R+1)$. In its prime factorization each prime power contributes at most one carry per level by the factorial formula. All primes at most $\sqrt R$ together contribute at most $R^{\sqrt R}$. Larger primes occur at most once. Those up to $R/3$ contribute at most $4^{R/3}$, and those in $(R/3,R/2]$ do not occur. The remaining contribution is at most $R^k$, proving the bound. Since each of the $k$ stores also pays at least $\log_2(R/2)$, we have $T=\Theta(k\log R)$ and $k=\Theta(T/\log T)$.

## Comparison with the earlier compiler check

The [Cook–Reckhow transfer](../../v1-audit/162/Cook.md) uses an explicit print of 1 or 2 to produce a positive or zero result in register zero. We independently checked the subscript of the load charge against [Table I, p. 356](https://www.cs.utoronto.ca/~sacook/homepage/rams.pdf#page=3). The second term charges the pointer register. The source recognition convention, nonnegative writes before the answer and accounting of the last print support the compiler check. Its [final block][compiler] actually writes register zero on every answer path, so the missing-address case is impossible there. The proof covers the stated single-answer prefixes. An arbitrary earlier output stream is outside that checked premise.

## Replay and limits

Run the following under Lean 4.34.1 in the pinned Note 17 Mathlib environment. Use absolute paths and Python 3.10 or later.

```sh
lake env sh /path/to/crypto-notes-audit/audit-dec27/runs162/replay.sh /path/to/crypto-notes
```

The [extractor](extract.sh) narrows imports and removes the unused opening of Filter. It keeps the source language abbreviation and instruction through decision definitions. The [runner](replay.sh) concatenates these definitions and the three checks, omitting their local imports. It checks 16 axiom reports against [expected.log](expected.log) and the simulations against [words.log](words.log) and [gaps.log](gaps.log). The fixed programs, counting argument and application to the space theorem are written proofs. The simulation tests implement the instructions separately and cover 85,995 word/modulus pairs, 512 selected prime sets and four gap sequences. They do not recompile the upstream theorem.

[result]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/languages.tex#L32-L36
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/languages.tex#L74
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/languages.tex#L76-L82
[sign]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost/Statement.lean#L62-L71
[trie]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost.lean#L8-L28
[step]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost/Statement.lean#L14-L65
[lemma]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/tex/languages.tex#L40-L48
[conclusions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost/Statement.lean#L73-L82
[compiler]: ../../v1-audit/162/Cook.lean#L97-L112
