# Note 173 · Can the search hierarchy be lost in the encoding?

**The separation survives.** There are two genuine obligations between the [formal statement][statement] and the [paper's black-box conclusion][gi]. Three queries alone give no uniform time bound on checking an answer. And an oracle machine can spend arbitrarily long on sufficiently long addresses, whereas Lean requires a common height for **all** its trees. We checked both, including the actual clause codes and targets with unbounded sets of answers.

## The source problem has a uniform verifier

Lean's [easy check][easy] supplies a constant-height tree separately for every input and proposed answer. The actual [three-query proof][false] only needs the three addresses on which the result depends. It uses [a noncomputable inverse][inverse] and need not decide efficiently whether the encoded triple is a clause.

The scale matters. At $a=1$ the [paper's first lift][layout] has three old variables and five old clauses. The [arithmetic lift][clauses] creates a variable chain for **every** integer from zero through $B$, where $B$ is obtained from 12 by ten iterations of $t\mapsto8t^2+2t+3$. This [literal bound][uniform], using [the ten-step recurrence][recurrence], has **6,758 binary digits**. Even at this input, the padded family contains at least $B+1$ distinct clauses, by taking the first split endpoint on each of those chains. The paper's family has $11+18\cdot2948+15\cdot242+5\cdot11=56{,}760$ clause occurrences. This is a separate padding step from [the extra table positions in finding 93](README.md).

Here is a direct verifier for each fixed number of lifts. Invert a positive [pair code][codes] $n$ by taking $s=\lfloor\sqrt{n-1}\rfloor$, $x=n-1-s^2$, $y=s-x$. Reject $x>s$. Indeed $n-1=(x+y)^2+x$ lies between consecutive squares. Zero terminates a tuple. Demand exactly three literal codes. Strip the low bit of each and inspect the three variable tuple lengths.

| Construction | Lengths | How to recover the indices |
|---|---|---|
| Ordering | 222 | Check signs and repeated indices for the diagonal or transitivity clause. |
| Ordering split | 333, 323 | The first auxiliary variable gives the piece number and owner. |
| Root color | 333 | Check the row, color and remainder, with the separate row-zero rule. |
| Matching split | 555, 545 | The first variable gives piece, chain name, link, direction and row. |
| Exclusion | 444 | Two different pairs must agree in exactly one coordinate. This gives the direction. |
| Color transfer | 433 | Read the pair from the first variable and the color from the second. |
| Value transfer | 426, 466 | The first variable contains the prior clause and position. The last sign fixes the target value. |
| Final row | 666 | Read the prior triple and the common row. |

At a lift, distinguish one-entry variable-chain names from four-entry clause-chain names. Check the former against the previous bound, including unused numbers. For the latter check the position and recursively verify the embedded triple. Check every range and **re-encode the complete ordered triple including signs** using [the constructors][constructors]. This both rejects spurious parses and accepts each generated case. The test uses a fixed number of integer operations per level. The [bound recurrence][uniform] has fixed depth for fixed $d$, hence polynomial bit cost. Three oracle reads finish the test. For input zero Lean explicitly supplies answer zero. The paper's [unrestricted zero-input branch][gi] can be restricted to that answer without changing a positive instance.

## Why the difference of languages matters

[Theorem 7.1][separation] concerns all models. Finite testing alone cannot establish the separation. Every fixed standard numeral instance of the bounded separating assertion already holds in the lower theory. In each model all numbers below a standard numeral are standard by discreteness. Terms on numerals have their usual values, so the instance reduces to the natural numbers with the oracle restricted to standard indices, where the upper theorem applies for every oracle. A lower countermodel must fail at a **nonstandard input**.

Lean uses [Buss's base language and induction][language] with [all parameter assignments][semantics]. For the paper's additional polynomial-time symbols we use [Buss, Theorems 1.3.3.3–4 and 1.3.4.1][buss] and the [paper's definitional-extension convention][pv]. At levels at least one, the functions have provably total, unique bounded definitions. An oracle atom on a new term can existentially certify the value or universally guard over its unique graph. For a sharp bound use the length of an old majorant and guard by the actual bound. This preserves the induction level, so a lower countermodel expands. In the upper direction take a reduct. Ordinary first-order completeness relates consequence to proof. A countable language needs only a countable countermodel to refute consequence.

For the named [Proposition 17.3][named], a mere assignment map on natural numbers would be insufficient. The decoding above uses fixed-depth arithmetic, comparisons, integer square root and division. Its constructor identities follow from the consecutive-squares calculation and tuple concatenation even on nonstandard numbers. Map unused old variable names to one fixed old variable. Recursively map clause names to their recovered paper indices, and map each table, match, auxiliary and value variable by these indices as in [the lift reading][reading]. Endpoint tables use the mapped source and target. Recode signs since [paper literals][paperlit] use even for positive and Lean uses odd. Every coded clause then reads as a paper clause. Pulling an assignment back by this polynomial-time map with parameter $a$ preserves induction. The [same defining formula][definable] and [upper proof][upper] therefore apply. For the lower bound the [decision-tree transfer][tree] only needs the standard assignment map. More directly, a reduction on the paper family would run on the [formal family][internal] by restricting the input assignment to genuine names and including each returned paper clause among the formal clauses. [The inclusions](README.md) cost no extra queries.

## Can long answers or addresses bypass the lower bound?

Fix a target $Q(b,y)$ satisfying the [lower theory's premise][total]. There is a single term $t(b)$ such that the theory proves a solution exists with $y\le t(b)$. This bounds **one solution**, even if other valid answers are arbitrarily long.

If no term worked, first-order compactness would give a model and input $b$ with no solution below any term in $b$. For finite lists of terms use their sum. Take the initial segment of elements bounded by such terms. It is closed under the operations. For smash, if $x\le s$ and $y\le u$, the length of $x\mathbin{\#}y$ is at most the length of $s\mathbin{\#}u$, so twice the latter number suffices as majorant. Bounded formulas are absolute on this segment. Induction transfers by applying ambient induction to $z\le c\to\varphi(z)$ for each endpoint $c$ in the segment, preserving the formula class. The segment would thus model the lower theory with no answer to $Q$, a contradiction.

Apply the lower bound to the fixed target $Q'=Q\land y\le t(b)$. It has the same formula class. [Term lengths][length] are polynomial in input bit lengths. Thus for target inputs of at most $k$ bits all valid answers to $Q'$ have length at most a polynomial $B(k)$. Tracing terms through the bounded quantifiers of $Q$ gives a further polynomial $L(k)$ bounding every oracle address that can matter for these answers.

Unroll the input, oracle and answer machines into trees only on these lengths. Give longer addresses the constant false tree and longer answers a constant output tree. No valid guarded answer is lost or introduced by changing the oracle tail. A polynomial-time reduction would yield a [Lean reduction][easy] of height polynomial in the source bit length, contradicting [the lower bound][hard] polynomial in the source **value**. The target and guard are fixed before taking the exponent. This argument does not require closure of the lower theory under an arbitrary external oracle computation.

## Evidence and limits

[Cutoff.lean](Cutoff.lean) uses the pinned reduction type and checks class preservation, guarded totality given the model bound, and the simulation given the two length bounds. See [its log](Cutoff.log). Compactness, the language and decoder arguments, and polynomial cost are written proofs. The last step to the named game problems uses the external completeness result cited in [Corollary 17.7][gi]. Lean states separation of the classes and does not define those games.

[The decoder](decode.py) was compared with forward generation on the base problems through $a=5$ and selected chains containing 56,760 and 1,178,135 distinct first-lift triples at $a=1,2$. It also checks sign flips, second-lift answers and the exact 6,758-bit endpoint and its successor. These are finite tests. See [the log](decode.log).

With Lean 4.34.1 on PATH and Mathlib on LEAN_PATH, [this replay](replay.sh) rebuilds the six required upstream modules from pinned Git objects in a temporary directory. It does not rebuild the full project.

~~~sh
sh replay.sh /path/to/crypto-notes
python3 -B decode.py | diff -u decode.log -
~~~

[buss]: https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=24

[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L55-L69
[gi]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L169-L181
[easy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/BoundedArithmetic.lean#L152-L167
[false]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L22-L64
[inverse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Decoding.lean#L12-L33
[layout]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L28-L53
[clauses]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Clauses.lean#L103-L108
[uniform]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Uniform.lean#L113-L150
[codes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Codes.lean#L11-L29
[constructors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Clauses.lean#L39-L108
[separation]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/reach.tex#L7-L13
[language]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/BoundedArithmetic.lean#L73-L144
[semantics]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Semantics.lean#L49-L67
[pv]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L9
[named]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L84-L90
[reading]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/DecodingLift.lean#L14-L36
[paperlit]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L19-L24
[definable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Definable.lean#L22-L24
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L79-L107
[tree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic.lean#L17-L37
[total]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/BoundedArithmetic.lean#L148-L150
[length]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Unprovable/Answers.lean#L17-L37
[hard]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic.lean#L62-L79

[recurrence]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable/Uniform.lean#L25-L28
[internal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Unprovable.lean#L82-L92
