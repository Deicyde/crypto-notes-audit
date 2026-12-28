# Note 187 · What is lost at the linear endpoint?

**Finding 99 identifies an empty premise at one parameter value.** The formal versions of Theorem 1.1 and its two list variants cannot use an exact linear budget with constant success. The strict exponent conclusions survive. The finding supplies no counterexample to any main theorem.

## Scope of the result

At $\varepsilon=1$ [the introductory statements][intro] ask for [a solver][solver] at every sufficiently large length with a fixed positive success probability or advantage and a budget of at most $n$. This affects integer search, vector search and planted decision in each of the two cost models.

| Cost model | Reason the premise fails |
| --- | --- |
| [Circuit size][cost] | The $nD$ input wires already exceed the budget for all large lengths, where $D$ is the bit width of one entry. |
| [Formal RAM][bits] | One [input instruction][ops] reads a single bit, and at fixed length [the word width is public][width]. The adaptive probe estimates in both earlier checks rule out constant performance even with unrestricted computation between probes. |

The RAM condition matters. The authors [disclose the one-bit layout][scope]. Finding 99 supplies no lower bound for machines that can read an entire entry in one instruction.

## Recheck of the two main objections

**Can the machine choose which bits to read after inspecting the rest of the list?** Yes. The [selection proof](README.md) permits the tested subset to depend on every other entry. In the [independent proof][moment] the test for one position stops *before* reading bit number $d$ there. For all choices of other entries and coins, it belongs to a single fixed space of degree at most $d-1$ in that position’s bits. The argument bounds the discrepancies of a fixed basis first and only then allows the test to depend on those discrepancies. It does not assume independence of the selected test. For integer search the modular count is an upper bound because every exact zero is a modular zero.

**Could the success definition evade the probe count?** [Search][search] gives up or names one [increasing triple][triple]. A success therefore counts three distinct marked positions. [Planted decision][plant] exposes no distinguished position. The independent proof truncates the acceptance event and its complement separately, charging the probability of reaching the probe cutoff on the uniform run. It never assumes the planted position receives the average number of probes under planting. The resulting bounds require $\Omega(n\log n)$ expected probes on a uniform input for fixed positive performance, while the formal budget is worst case.

## Consequence for the paper

The [paper][paper] requires each strict saving $\varepsilon'<1/6$ at this endpoint in the two search cases and each $\varepsilon'<1/(2\rho)$ in the planted case. As in [the earlier review](README.md), a solver of cost $n^{1+o(1)}$ and constant performance in the formal model would suffice. For search choose $0<\delta<\min(1,1-6\varepsilon')$ and apply [the theorem][integer] at $\varepsilon=1-\delta$. For the [planted version][other] replace $6$ by $2\rho$. This leaves open whether such a solver exists. It also leaves the [separate procedure question][scope] untouched.

The [triangle theorem][triangle] already uses a weak solver at exponent two when $\varepsilon=1$. It allows slack in cost and success. The [earlier exact-quadratic check][triangleCheck] concerns a stronger premise and does not establish vacuity for that theorem.

## Reproduction

Replayed [probes.py](probes.py), [groups.py](groups.py) and the Python and Lean checks listed in the [second review’s runner][replay]. The two local Python logs, the second review’s finite-test log and all ten Lean 4.34.1 dependency reports matched. The general argument from the machine definitions to the estimates and the application of the strict exponent inequalities were reviewed by hand. No full upstream rebuild was performed.

[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L18-L37
[solver]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L96-L105
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/tex/intro.tex#L12-L16
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L69-L79
[bits]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L35-L59
[width]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Wedge/Reading.lean#L83-L98
[ops]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L11-L89
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L92-L100
[triple]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L11-L18
[plant]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L120-L124
[moment]: https://github.com/Deicyde/crypto-notes-audit/blob/52168d722715c1c0c1d8cf144c3d9eb28fca6342/audit-dec27/probes187/README.md
[integer]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Introduction.lean#L15-L35
[other]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Introduction.lean#L37-L48
[scope]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/README.md#L62-L76
[triangle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L70-L80
[triangleCheck]: https://github.com/Deicyde/crypto-notes-audit/blob/52168d722715c1c0c1d8cf144c3d9eb28fca6342/audit-dec27/weak187/Endpoint.md
[replay]: https://github.com/Deicyde/crypto-notes-audit/blob/52168d722715c1c0c1d8cf144c3d9eb28fca6342/audit-dec27/probes187/replay.sh
