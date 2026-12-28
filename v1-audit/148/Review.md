# Note 148 · Exactly which oracle widths are needed?

**For either witness language in the proof of Theorem 1.2, the freedom to change tables at any infinite set of widths suffices. No finite set works for every promised starting sequence.** The widths may have arbitrarily large gaps. Finding 66 leaves Theorems 1.1 and 1.2 intact.

Here a width $k$ specifies two sign lists of length $N=2^k$. “Editable” means that the table may be replaced with any promised table of that width. We ask whether, for **every** promised starting sequence, there is a way to change only the editable tables and obtain one oracle whose witness language is in BQP and outside $\mathrm{Mod}_p\mathrm{PH}$ relative to that oracle for every prime $p$.

## Three different lengths

The [overview][overview] says “For lists of any length” in describing the quantum algorithm. [The paper][intro] sets $N=2^k$ before defining the problem. [Lean][defs] indexes each list by $k$ bits with the same YES threshold $F\ge3/5$ and NO threshold $|F|\le1/100$. The [circuit statement][bound] uses $k=\log_2 N$ and requires correctness [only on the promise][solved]. [Different extensions](../../findings-66-68/Forrelation.md) to other list sizes can make the classical lower bound fail or survive at those sizes. Neither extension is needed for Theorem 1.1.

For Theorem 1.2 the [tested word][paper] is $1^k$. An [oracle address][address] for its table has length $k+1$, with one selector bit and $k$ position bits. Every nonempty query, even one much longer than the tested word, already refers to a table of the permitted shape. The empty string can stay outside the oracle.

## Why protecting just the chosen table would fail

Write $b=(1,1,1,-1)$. Use identical lists built from $\lfloor k/2\rfloor$ tensor copies of $b$, with an additional all-plus pair of entries for odd $k$. Since $H_4 b=b$ and the Walsh matrices factor by bits, the scores are $1$ and $1/\sqrt2$ respectively. Both are YES. Negating both lists preserves the score and changes the first oracle bit from zero to one.

Consider two deterministic polynomial-time oracle machines. On an input of length $r$, machine A returns the oracle bit at $0^{r+2}$. Machine B returns the complement of the bit at $0^{r+1}$. Test A at $1^k$ and B at $1^{k+1}$. They query exactly the same address. With the tables above, A errs and B is correct. Negating both lists of table $k+1$ forces B to err but erases A’s error. This works at every $k$, even though **every language label stays unchanged**.

The paper explicitly prevents this change when choosing later widths. Lean [freezes an entire prefix][baire]. The example tests the need for that step.

## Checking the separation for the actual machine class

If the editable set $S$ is finite, take the all-YES background just constructed. The paper’s unary language is then all unary words up to finitely many exceptions. Lean’s language is all words up to finitely many exceptions. Either is in deterministic polynomial time after every allowed change. This disproves the guarantee for finite $S$.

Now let $S$ be infinite and start with any promised sequence.

1. **Fix the descriptions before the oracle.** For each prime $p$, [the class cover][class] takes a countable family of polynomial-time deciders. [The ModPH proof][cover] adds finite lists of existential, universal and modulo-$p$ quantifiers with natural-coefficient witness-length polynomials. The base [decider simulation][decider] and [composition][comp] give each description a fixed circuit depth $h$ and polynomially bounded exponent $s(k)$. This family covers the class for every oracle. Enumerate the descriptions for all primes together, repeating each infinitely often.
2. **Find a fresh error.** On $1^k$, the [circuit][cost] has at most $2^{s(k)}$ gates and asks strings of length at most $s(k)$. Hold all other tables fixed for this comparison. [Substitution][wire] gives variables for its addresses and constants for all other queries, preserving the budgets. The [eventual size bound][growth] takes $\varepsilon=1/(12(h+1))$. It uses depth $h+1$ and size at least four to cover small budgets. A correct circuit would need at least $2^{2^{\varepsilon k}}$ gates. Eventually $s(k)<2^{\varepsilon k}$. The cutoff depends on the machine, **uniformly in the other tables**. Hence [some promised table forces an error][error] at every sufficiently large $k$.
3. **Preserve the error.** At stage $i$ take such a $k\in S$ at least $i$ and beyond the frozen prefix. Change only table $k$. Freeze all widths strictly below $\max\{s(k),k+1\}$. A query to table $j$ has length $j+1\le s(k)$, so [later changes preserve the machine’s answer][freeze]. The second term in the maximum protects the target bit even for a machine that never queries its own table. Lean uses the larger cutoff $s(k)+k+1$.
4. **Take the final oracle.** Each width stabilizes and retains its promise. Each description errs at infinitely many widths. The paper’s unary language and Lean’s length language [can disagree on other strings](../../audit-dec27/law148/README.md), but agree at every $1^k$ used here. The [quantum program][quantum] reads the table at the input length without needing to decide membership in $S$. Checking that all input bits are ones gives the unary version. Thus a single oracle works across [all primes][oracle].

The finite case concerns this guarantee for arbitrary starting sequences. It does not exclude a particular background that already gives a separation.

## Evidence and limits

Run these commands from this directory and compare the [Lean reports](Sparse.log) and [finite results](blocks.log).

~~~sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Sparse.lean
python3 -I -B blocks.py
~~~

[Sparse.lean](Sparse.lean) proves the diagonal implication for tables whose types can vary with width, assuming finite dependence and eventual local errors. Use the promised subtype for each table. The application to the source and the finite-set argument are written proofs. [The integer check](blocks.py) verifies the change of errors through width 15, all addresses through width 7, and 2,080 combinations of target width and query bound.

We reproduced the earlier [length checks](../../findings-66-68/forrelation_checks.log), [six Lean reports](../../findings-66-68/Forrelation.log), [promise estimates](promise.log) and [22-report witness comparison](../../audit-dec27/law148/README.md#reproduction-and-scope). No full upstream build was run.

[overview]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/README.md#L5-L9
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/intro.tex#L7-L26
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Definitions.lean#L21-L42
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Statements.lean#L31-L44
[solved]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Promise.lean#L29-L34
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/tex/circuits.tex#L89-L97
[address]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Tables.lean#L14-L37
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L19-L32
[wire]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L24-L37
[growth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/LowerBounds.lean#L133-L144
[error]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L47-L60
[cover]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Classes.lean#L96-L118
[freeze]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L39-L45
[oracle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle.lean#L20-L31
[quantum]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/QuantumCircuit.lean#L157-L173
[baire]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Diagonalization.lean#L74-L97
[class]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Classes.lean#L16-L47
[decider]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L129-L135
[comp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000148-forrelation-not-in-ac0p/lean/Forrelation/Oracle/Machines.lean#L60-L81
