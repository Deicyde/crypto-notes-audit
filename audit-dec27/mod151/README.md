# Note 151 · How long must a fixed modulus wait?

**The word “fixed” in the [consequence of Theorem 3.3][paper] matters.** The paper and [Lean statement][statement] agree. The positive constant can be the same for all moduli. The input length at which the bound starts to hold must depend on the modulus. We checked that this dependence persists when both the modulus and its distance from the input length tend to infinity. Theorem 1.2 for majority is unchanged.

Let $L(n,q)$ be the minimum number of literal occurrences in a De Morgan formula deciding whether the number of ones in an $n$-bit string is divisible by $q$. Put $g(n)=(\log_2 n)^{2\cdot 10^{-6}}$. For a single constant $c>0$ write $N_c(q)$ for the **first** length from which $L(n,q)\ge c n^2 g(n)$ holds for every subsequent $n$. The [original proof][proof] uses $n\ge4q$.

[Our Lean proof](Applied.lean) gives one $c>0$ for which the following bounds hold for every sufficiently large $q$.

$$
q+\lfloor\log_{16} q\rfloor < N_c(q)\le \left\lceil\frac{4(q-1)}{3}\right\rceil.
$$

The left inequality is necessary for **every** fixed positive $c$ for which a cutoff exists. The right inequality is sufficient. The exact minimum cutoff remains open in this comparison.

## Where the lower bound applies

The [source definition][jump] compares the layers at weights $k-1$ and $k+1$. It asks that every input from one layer have an answer different from every input from the other. For $1\le k<n$ both layers exist. When $q\ge3$, at most one of the two weights is a multiple of $q$. Thus the function jumps precisely when either is a multiple.

[Layers.lean](Layers.lean) constructs the layer witnesses and proves the equivalence. To leave distance at least $r$ from each endpoint, a multiple must fall between $r-1$ and $n-r+1$. For $r\ge2$ and $2r+1\le n$, that condition also suffices. Move one step from the multiple toward the middle. At $n=2r$ there is only one possible centre, and it must be adjacent to a multiple.

* The obvious necessary condition is $q+r-1\le n$. With the same width assumption, it works for **every** such $q\ge3$ exactly when $3r\le n+5$. When this fails, $q=r-2$ misses the interval. At $n=15,r=7,q=5$, for example, the interval $[6,9]$ contains no multiple of five.
* [Cutoff.lean](Cutoff.lean) specializes to the [source's middle range][middle]. For $n\ge5$, a jump with $n/4\le k\le 3n/4$ exists **exactly when** $4(q-1)\le3n$. At $n=12$ the case $q=10$ still works at $k=9$, whereas $q=11$ has no middle jump. The criterion is exact for this proof step only.
* [Fraction.lean](Fraction.lean) covers any fixed positive fractional distance below $n$. For every integer $j\ge4$, if $n\ge j^2$ and $3\le q\le n-\lfloor n/j\rfloor$, we obtain the lower bound with constant $c_0/(2j)$ from Theorem 3.3. Indeed there is a jump of radius $r$ with $n\le jr$ and $n\le r^2$. Hence $g(n)\le2g(r)$.

The [proof of Theorem 1.2][majority] uses the majority jump directly. The modulus is introduced only in the next corollary.

## Why a uniform cutoff fails

[Signs.lean](Signs.lean) checks the endpoints in the original [formula model][model]. If $q>n$, only the zero input is accepted and the exact size is $n$. For $q=n\ge2$ both constant strings are accepted and the size is exactly $2n$. Every variable must occur with both signs for every $2\le q\le n$. Compare zero with a singleton, then compare a weight-$q$ input containing the chosen variable with that same input after its removal.

A growing gap between $n$ and $q$ does not rescue uniformity. Put $q=n-s$ with $0\le s\le t=\lfloor\log_{16}n\rfloor$. The two accepted weights are $0$ and $n-s$. The latter says exactly $s$ zeros. It suffices to test at least $s$ zeros and negate the test for at least $s+1$.

[Halves.lean](Halves.lean) constructs the tests using the source's [minimum-size inequalities][measure]. For at most $2^d$ inputs, split the set into two parts of size at most $2^{d-1}$. To test for $k$ zeros or more, OR the $k+1$ ways to ask for at least $i$ in one half and $k-i$ in the other. Both copies are charged at every split. With $w(0)=0$ and $w(k)=4^{k-1}$ for $k\ge1$, the sum of the charges on one side is at most $4w(k)/3$. Induction gives a formula of size at most $(8/3)^d w(k)$.

[Upper.lean](Upper.lean) takes $d=4(t+1)$. Since $8^4\cdot4<203\cdot3^4$, the two tests together with the test for zero ones cost at most

$$
n+2\cdot203^{t+1}.
$$

Meanwhile $n^2\ge256^t$. [AllLengths.lean](AllLengths.lean) proves the ratio goes to zero uniformly over that entire band. [Asymptotic.lean](Asymptotic.lean) also follows the particular lengths $n=16^t$ where the smaller budget $n+2\cdot203^t$ suffices. Thus even omitting the last $\lfloor\log_{16}n\rfloor$ possible moduli leaves a counterexample at the upper endpoint of the retained range.

Finally, for **each** sufficiently large $q$, take $n=q+\lfloor\log_{16}q\rfloor$. This places $q$ in the band. [Window.lean](Window.lean) formalizes the resulting delay and proves that the minimum defining $N_c(q)$ is attained for the chosen constant. These are comparisons with a stronger uniform assertion. They give no counterexample to the original theorem.

## Replay

Use Lean 4.34.1 and a clean source checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`. With absolute paths, run

~~~sh
SOURCE=/path/to/crypto-notes
AUDIT=/path/to/crypto-notes-audit
CHECK="$AUDIT/audit-dec27/mod151"
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build Majority.Background.FormulaSize Majority.Statements.Formulas \
  $(python3 -I -B "$CHECK/bundle.py" "$SOURCE" Bound151 --imports)
lake env sh "$CHECK/replay.sh" "$SOURCE"
~~~

The [runner](replay.sh) loads the five original definition and background modules and [recovers 46 additional modules](bundle.py) from the pinned commit in three batches. Only their imports and file boundaries are reorganized. Upstream linters are disabled. [The ten comparison files](assemble.py) are checked with warnings treated as errors, with no proof placeholders. [Applied.lean](Applied.lean) uses the source's actual jump theorem and middle-layer proof. It also checks the axiom dependencies of the original majority and fixed-modulus results. The [expected reports](expected.log) and [clean replay](verified.log) can be compared directly.

The [finite check](finite.py) independently enumerates 32,886 length and modulus pairs. It checks the split formulas through 17 bits on 786,390 input and deficit pairs. The [log](example.log) lists illustrative formula budgets. These counts are for one construction, with no claim that its formulas are minimal.

The checked run uses the batched imports above. It does not establish that a separate build retaining every original file boundary has completed.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/tex/parity.tex#L78-L84
[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Statements/Formulas.lean#L45-L53
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L143-L154
[jump]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Definitions/Functions.lean#L40-L54
[middle]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L92-L101
[majority]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/SymmetricFunctions.lean#L128-L141
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Definitions/Formulas.lean#L7-L21
[measure]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000151-majority-superquadratic-formulas/lean/Majority/Background/FormulaSize.lean#L117-L142
