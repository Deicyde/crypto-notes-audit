# Note 176 · One lookup changes the answer

A loop has two ends at the same vertex. Reading the same bit at both ends cancels it when adding modulo two. Reading different bits from the same table can change the sum. The explicit function used to prove Theorem 1.2 allows both choices.

The [paper starts with loopless graphs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/model.tex#L5) and [chooses one table entry per incident edge](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/tex/circuits.tex#L18-L21). The [general Lean equation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Circuits.lean#L83-L93) uses only edges crossing out of the vertex. The authors [disclose that their explicit family reads a loop twice](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/README.md#L55). The extra freedom is that each end can have its **own address**. The [explicit equation and output definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L21-L38) allow that even when both ends belong to the same edge.

## Two inputs to the explicit function

At the origin of the [Margulis graph](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Expander.lean#L25-L45) of side at least two, four edges cross out of the vertex. Two loops account for the other four ends. Select just two equations there. Use address 0 everywhere in the first and demand sum 0. The second demands sum 1.

| Second equation | Common solutions on the seven cells used across the examples | Function output |
|---|---:|---:|
| Use address 0 everywhere | 0 of 128 | 1 |
| Change the incoming end of the first loop to address 1 | 32 of 128 | 0 |
| Drop the loop terms in either pair | 0 of 128 | 1 |

Initially the same sum must equal both 0 and 1. After the change, set just the newly read cell to 1 and every other cell to 0. Both equations now hold. The function outputs 1 exactly when the selected equations have **no** common solution. Erasing loops projects both inputs to the same contradictory pair of crossing-edge equations.

The [Lean proof](176/LoopPorts.lean) combines the four common crossing bits into their parity and checks the contradiction, the satisfying assignment and cancellation at equal addresses. The [Python check](176/loop_ports.py) enumerates all 128 assignments on sides 2, 3 and 17 using the graph's edge coordinates. [Results](176/loop_ports.log).

## How often can a loop matter?

With [one-bit addresses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Formula.lean#L20), there are 2⁸ address lists and two target bits at the origin. Of the 512 indexed equations, 384 depend on a loop entry. This counts indices, including different lists with identical sums. With *q* available addresses, the fraction is 1 − 1/*q*². Only one in *q* choices at the second end matches the first, independently for each loop. This fraction concerns the origin alone.

The small sides and one-bit census illustrate the local equations. The proof [chooses much longer addresses and large graphs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Expander.lean#L16-L23). The two-input example still works there because it needs only two distinct addresses, and the [enumeration covers every equation for sufficiently large inputs](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L97-L131).

## What the theorem needs

[Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Statements.lean#L63-L74) asks for the existence of a hard monotone function computable in polynomial time. It does not require equality with the function obtained by deleting loops. [The embedding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L27-L33) assigns addresses by edge, so both ends of each loop get the same address. That recovers every crossing-edge equation. The [last step of the proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L124-L131) uses that direction only. The extra equations change some outputs of the explicit family while preserving the argument for the lower bound.

[All examples and reproduction instructions](README.md)
