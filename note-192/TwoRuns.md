# Note 192 · Two varying runs suffice, and one cannot

**A single binary word equation can have undecidable solvability when only two literal runs vary.** Both runs are copies of the same $a^r$, one per side. Every variable occurs exactly once on each side. The variables, their order on each side, all other literals and all side constraints are fixed. The only side constraints are pairwise equalities of variable lengths. Two is minimal when counting variable-length literal blocks across the two sides separately.

This is a deduction from Note 192. The argument uses the stronger [first-length realization lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L31-L40), which supplies a **strictly** regular instance for each recursively enumerable set. A fixed instance with an unspecified undecidable set of lengths would not by itself justify the divisibility test below.

## A fixed equation with specially chosen lengths

Let $H$ be the [recursively enumerable undecidable halting set](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Main.lean#L45-L52) used upstream. Write $p_i$ for the primes in increasing order from $p_0=2$. The set

$$
D=\{p_i-1:i\in H\}
$$

is recursively enumerable. Enumerate $H$ and compute the corresponding primes by trial division. Apply the first-length lemma over $\{a,b\}$, $a\ne b$, to $D$. This fixes a constrained equation in which $X_0$ occurs and the attainable values of $|X_0|$ are exactly $D$. By [strict regularity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L43-L53), every variable occurs once per side, possibly in different orders. [All variables mentioned in constraints occur in the equation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000192-word-equations-length-undecidable/lean/WordEquations/Definitions.lean#L66-L83).

Here is the fixed preprocessing that leaves only pairwise constraints. For each affine equality move negative terms across to get $A=B$ with nonnegative coefficients and constants. Make two disjoint fresh patterns $U,V$ for $A$ and two $Y,Z$ for $B$. A constant $c$ becomes $a^c$. A term $t|W|$ becomes $t$ fresh variables, each tied in length to $W$. Append

$$
U a Y\, Z b V = Z a V\, U b Y .
$$

Each fresh symbol occurs once per side. Both halves of this test have length $A+B+1$. If $A<B$, the two half comparisons require position $A$ of $Z$ to be both $a$ and $b$, with positions starting at zero. If $B<A$, position $B$ of $U$ gives the contradiction. For $A=B$, fill every fresh word with the required number of copies of $a$. Each appended test has equal total length on both sides, so splitting from the right recovers the old equation and all tests separately. This preserves exactly the original word solutions after projection. Denote the resulting fixed equation by $L=R$.

## The two runs

For input $j$ compute $r=p_j-1$ and use the equation

$$
L\,b\,X\,b\,a^r = R\,b\,a^r\,b\,X .
$$

Here $X$ is one fresh variable and the additional fixed constraint is $|X|=|X_0|$. The leading $b$ on each suffix keeps the varying runs isolated from the old literals. Both are nonempty since $r\ge1$. The suffixes have the same substituted length, so the new equation is equivalent to $L=R$ together with

$$
X\,b\,a^r=a^r\,b\,X.
$$

For every $r\ge0$ this last equation has a solution of length $k$ exactly when $r+1$ divides $k+1$. If $k<r$, compare position $k$. If $k=r$, necessarily $X=a^r$. If $k>r$, the word $X$ must start with $a^r b$. Removing that prefix and cancelling leaves the same equation on the remaining word. Thus the solutions are exactly $(a^r b)^h a^r$ for $h\ge0$.

The old equation only permits $k=p_i-1$ with $i\in H$. The suffix therefore asks whether $p_j$ divides some $p_i$ with $i\in H$, equivalently whether $j\in H$. For a yes input take $X=a^r$. No contents of $X_0$ need to be copied. A procedure promised to halt and answer correctly on just these instances would decide $H$. The fixed data need only exist because each finite choice can be hard-coded. Constructing the two explicit runs from $j$ is computable.

## Why a single varying run cannot suffice

With exactly one occurrence of every variable on each side, the total substituted variable lengths cancel. The number of literal letters on the two sides must therefore agree. If only one block on one side has variable length $r$, all other data being fixed, this condition permits at most one value of $r$. The solvable set of run lengths is empty or a singleton, in either case decidable. This is a lower bound on the number of varying **blocks** in this fixed syntax. The two-run construction uses just one numerical parameter.

## Checks and limits

[Runs.lean](Runs.lean) proves the divisibility equivalence for all natural lengths and the exact split with arbitrary old words. [The finite check](two_runs.py) enumerates 557,039 binary substitutions and 99,225 comparisons with old prefixes, then checks 16,384 pairs of primes. To reproduce [the Lean output](Runs.log) and [finite checks](two_runs.log), run

```sh
lean +leanprover/lean4:v4.34.1 -DautoImplicit=false Runs.lean
python3 -B two_runs.py
```

The compiler and undecidability reduction above are mathematical proofs. The new Lean file checks the word identities independently of Mathlib. No bound on the total number of variables or length classes is claimed.
