# Finding 65 · When can deleting loops change the answer?

**The explicit circuit problem and the formula printed by the explicit construction behave differently.** For a family of 20 selected equations on the side-three graph, deleting loop terms changes the answer for **1,048,320 of 1,048,576** ways of choosing the right sides. For the CNF, every assignment violates exactly the same number of clauses before and after removing the loop information. That identity extends the short-refutation argument to the numbered formulas actually used in Theorem 1.1.

## A sharp bound for the circuit problem

Write n ≥ 2 for the side of the [Margulis graph](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Expander.lean#L25-L52) and q = 2ᵗ for the number of addresses. Each of the n² vertices has eight ports. The [explicit circuit input](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L21-L46) selects equations. Each port reads a cell in its edge's table and the eight bits must sum to a specified bit modulo two. Two ports of a loop can select different cells in the same table. Compare two outputs on exactly the same selection.

- F = 1 when the full equations are inconsistent.
- G = 1 when the equations left after deleting both terms of every loop are inconsistent.

Always F ≤ G. Any solution after deletion extends to a full solution by zeroing every loop table.

Fix the selected vertices and address lists, and vary only their target bits. This defines two matrices with the same rows, one with the loop columns and one without. Denote their ranks by R and C. The feasible targets are nested vector spaces of dimensions C and R. Among feasible targets for F, the fraction rejected by G is **1−2^(−(R−C))**.

### Counting the missing dimensions

In each direction a loop occurs when 2x = 0 or 2x+1 = 0 modulo n, with x the transverse coordinate. For odd n there is one solution to each equation. For even n the first has two and the second has none. Thus exactly two coordinate values trigger one loop in each direction. There are 4 vertices with two loops, 4(n−2) with one loop and (n−2)² with none. This gives **4n loop edges**.

Each loop contributes at most q−1 independent columns. Every row reads two cells from the loop or none, so the sum of its q columns is zero. Consequently R−C ≤ 4n(q−1).

For every n ≥ 3 one can attain the bound with the following fixed selection.

1. At each of the 4n−4 vertices with loops take the equation with every address zero.
2. For each loop add q−1 equations at its vertex. Change the incoming address of this loop alone to each nonzero address in turn.

The baseline rows on crossing edges are independent. They are a proper subset of the vertex incidence rows of a connected graph. A dependence would select a nonempty proper set of vertices with no edge leaving it. Connectivity also follows directly because composing one horizontal shear with the inverse of the other gives a unit step, and likewise vertically.

Subtract the baseline at each vertex from every added row there. The result reads only the difference between the selected cell and cell zero on one loop. These 4n(q−1) differences can be prescribed independently. Thus every target is feasible in the full system, and exactly **one in 2^(4n(q−1))** is feasible after deletion. For n = 3 and q = 2 this gives 20 equations and just 256 feasible targets after deletion. The [exact enumeration](port_rank.log) generates both spaces of targets.

These are actual input positions for every sufficiently large member of the explicit family. The [enumeration](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L89-L105) is onto once the equations fit. Select one index per desired equation and set every other input bit to zero. The example at side three illustrates the count. The general construction applies to the [large sides and long addresses](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Expander.lean#L16-L23) used by the proof.

### Under uniformly random input bits the difference is rare

This is another probability model. Now each indexed bit selecting an equation is an independent fair coin. A full list has n²q⁸ address patterns, each with two possible targets. The matrix on the list has rank

> R = 4n²(q−1) + n²−1.

Indeed, varying one port at a time gives the q−1 independent cell differences on every edge, including loops. The all-zero address rows have rank n²−1 by connectivity. Summing the entries of a row within each table kills all cell differences and maps those baseline rows to the incidence rows, proving the dimension count.

For each feasible vector of targets, at least n²q⁸ bits specifying the opposite targets must all be zero. Repeated indices can only add restrictions. A union bound over the 2ᴿ feasible vectors gives

> Pr[F ≠ G] ≤ Pr[F = 0] ≤ 2^(R−n²q⁸).

For n = 3, q = 2 this is at most **2⁻²²⁶⁰**. The earlier near-certain disagreement uses a sparse selection with one target per chosen row. It describes a particular family of inputs, with no implication that a typical uniformly sampled input is easy or hard in the worst-case circuit model.

### Both functions have the same lower bound

The [circuit lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Circuits/LowerBound.lean#L53-L56) requires that every crossing-edge equation is represented. For F this is the [equal-address embedding](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L27-L33). For G the same indices still work. To compute G in polynomial time, set the two addresses of each loop equal in every listed equation. Port comparisons and address copying are fixed-size operations on the existing encoding. The [same elimination algorithm](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L51-L85) now computes G. The [count and change of variables](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Function.lean#L109-L137) are unchanged, giving both families the same exponential lower bound. The [existence theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Statements.lean#L63-L68) does not require equality of F and G.

## The printed CNF preserves the exact number of false clauses

The [numbered formula](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Formulas.lean#L63-L83) in Theorem 1.1 lists a clause for every violating pattern of port views. A view contains the address, the pointer bit and the addressed cell. Its [literals](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Definitions/Formula.lean#L32-L44) require some part of the view to differ. The [list has no repeated indices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/PolyTime/Calculus/Coded.lean#L17-L22).

For any assignment, decode the edge views using the [injective numbering](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Formulas.lean#L117-L148). The two ports of each loop now necessarily show the same triple. A clause demanding different triples there is always satisfied. At each vertex only one pattern can match the assignment, and its loop contributions cancel in the parity test. Thus exactly one clause is false at each violated vertex and none at every other vertex. The crossing-only formula has this same count, **pointwise**, even though the two clause lists have different lengths. This assertion is stronger than both formulas being unsatisfiable.

### Consequence for the three stronger rules

The [authors distinguish](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/README.md#L55-L57) the short proofs for the crossing-only formula from the explicitly numbered variant. The pointwise count supplies the missing input to their [general short-refutation lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/StrongerRules/ShortProofs.lean#L20-L46).

Let w = 8(t+2), M = (4q)⁸ and N = n²M+1. The numbered formula has width at most w and fewer than N clauses. At each vertex u take the integer excess eᵤ equal to its charge plus outgoing hidden bits minus incoming hidden bits. Every edge cancels in the total and only the origin is charged. Thus ∑eᵤ = 1. If V counts false clauses then

> V = ∑(eᵤ mod 2) = 2(∑(−⌊eᵤ/2⌋) + 1) − 1.

For each u split −⌊eᵤ/2⌋ into one term per crossing-edge pattern, returning that value if the pattern matches and zero otherwise. There are fewer than N terms altogether. This is exactly the [local half-excess construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/StrongerRules/ShortProofs.lean#L95-L133), with the variables renamed by the injection. A term inspects at most w variables because its pattern specifies the cell in advance. Its absolute value is at most five. These facts verify the local-term hypotheses on the whole numbered cube, including unused variable names.

Use the general lemma with a = −1, and then the [conversion to refutations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/StrongerRules/Derives.lean#L120-L125). Each of RoundAny, MultiplyAny and BranchAny therefore has a refutation of the numbered formula with

- at most ((2w+1)5ʷ + 12)N² lines,
- degree at most 3w+1 ≤ 4w and at most one fixed variable per context.

The address length is fixed throughout the family and [the number of vertices grows at most linearly](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Explicit/Formulas.lean#L129-L142) in the family index. This gives quadratic length for the stronger rules on the very formulas for which the original rules require exponential length. The extension is a written deduction from the general lemma. The [upstream formal statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000176-lovasz-schrijver-exponential-length/lean/LovaszSchrijver/Statements.lean#L54-L59) still names the crossing-only formula.

## Reproduction

[port_rank.py](port_rank.py) checks the loop counts for sides 2 through 64, computes the ranks at eight parameter pairs and enumerates the side-three target spaces. [Output](port_rank.log).

[cnf.py](cnf.py) checks every local pattern for zero address bits, then all 65,536 hidden-bit assignments at side two. [Output](cnf.log). [FalseCount.lean](FalseCount.lean) proves the integer identity, loop cancellation, address-difference construction and example arithmetic. [Lean output](FalseCount.log). These are independent checks of selected steps. The general rank proof and the transfer to the stronger rules are written arguments.
