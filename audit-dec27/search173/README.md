# Note 173 · Why Theorem 17.5 chooses the target before the exponent

**No positive exponent works for all target problems, even if each gets its own starting point.** The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/arithmetic.tex#L94-L102) and [Lean statement](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Statements.lean#L64-L69) both put the choices in the right order. This check concerns the search hierarchy. It is independent of the [extra tables in the propositional construction](../../v1-audit/173/README.md).

For every fixed target $Q$ at the lower level, the theorem gives a positive $ε$ such that, for all sufficiently large $a$, reducing the hard problem at $a$ to $Q$ costs at least $a^ε$. A single exponent for the whole level would be stronger. **For every proposed $ε>0$, we construct one fixed target that beats it at arbitrarily large inputs.** This target is provably total even at level zero. The input to the target can be fixed before the source oracle is seen, as in Definition 17.4.

## The construction

The [source guarantee](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/BoundedArithmetic.lean#L148-L167) provides a constant $c$. Each answer to the source problem is at most $(a+2)^c$, and a decision tree reading at most $c$ bits tests any proposed answer. Totality guarantees at least one answer for every oracle. This holds for the [actual false-clause problem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L66-L103). A clause can be tested with [three reads](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Provable.lean#L55-L64).

1. Choose an integer $r$ with $rε>1$. Set $s=(r+1)c$. Given target input $b$, start with $t_0=b$ and use $t_{i+1}=t_i\mathbin{\#}b$, where [Buss’s smash](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/BoundedArithmetic.lean#L42-L64) gives $|t_{i+1}|=|t_i|\,|b|+1$ in binary digits.
2. The fixed target asks for a marked position between zero and $|t_s|$ inclusive. If none is marked, every position in that range is valid. The formula says $y≤|t_s|$ and $∀z≤|t_s|,\ α(z)→α(y)$. Its only quantifier is [sharply bounded](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Definitions/BoundedArithmetic.lean#L71-L87). Every model has a solution by cases on whether a marked position exists. The range is polynomial in the bit length of $b$ for each fixed $s$.
3. For $k≥\max(3,c)$ set $b=2^{k-1}$. **This same $k$-bit input works for every $a≤k^r$.** Mark $z$ precisely when it solves the source problem at $a$. Each oracle bit takes at most $c$ reads. The answer is copied unchanged. The target cannot use its fallback because
   $$(a+2)^c≤(k^{r+1})^c=k^s≤|t_s|$$
   and at least one answer exists.
4. At $a=k^r$ the reduction costs at most $k<a^ε$. Taking $k$ arbitrarily large defeats any proposed threshold for this target. In fact the same target beats the exponent at **every** sufficiently large $a$. Take $k=\lceil a^{1/r}\rceil$. Then $a≤k^r$ and $k≤2a^{1/r}<a^ε$ eventually since $1/r<ε$. This last rounding step follows by hand from the checked block bound.

The reduction pays for target input length, per-bit query depth and answer translation. It does not pay for solving the target. The target may need to inspect its whole range to certify that no mark exists. The theorem requires `EasyToCheck` only of the source. Each construction fixes $Q$ before varying $k$.

## Effect on the main statements

The [internal lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/Unprovable.lean#L82-L105) chooses its polynomial exponent from witnesses for the particular target. The [final proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic.lean#L62-L81) converts it to a positive exponent for that target. It even allows a [tree to select the input](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic/FalseClause.lean#L10-L23). Our fixed input is a leaf in that tree.

The [translation to a false-clause search](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic.lean#L17-L37) preserves the query bound. It substitutes variable names into the trees and maps solutions back to clauses. In particular it preserves a constant input. [Theorem 7.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/tex/reach.tex#L7-L12) only needs to rule out the short reduction of the selected problem to itself if the lower theory proved it total. That [argument](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/Arithmetic.lean#L40-L60) uses one target, so the nonuniformity of the exponent poses no problem.

## Reproduction and scope

Use absolute paths, the [pinned source](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) and Lean 4.34.1.

```sh
AUDIT=/path/to/crypto-notes-audit
SOURCE=/path/to/crypto-notes
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake exe cache get
lake build DepthHierarchy.Arithmetic.Standard DepthHierarchy.Arithmetic.Numbers Shared.Complexity.Boolean.DecisionTree
lake env sh "$AUDIT/audit-dec27/search173/replay.sh" "$SOURCE"
```

[Uniform.lean](Uniform.lean) uses the original formula, hierarchy, reduction and decision-tree definitions. It proves the syntax and semantics of the target, totality at every level, the range bound, the constant-input reductions and failure of a shared exponent for every source satisfying the stated conditions. The [runner](replay.sh) checks [six axiom reports](expected.log). The connection to the specific hard family and the use of the bound in Theorem 7.1 are source checks. This replay does not rebuild the separation itself.
