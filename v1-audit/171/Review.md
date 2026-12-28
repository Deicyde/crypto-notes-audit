# Note 171 · Does the lower bound say anything at depth one?

**It depends on the fixed system, even among complete systems.** At the [paper's smallest positive depth][paper], two fixed complete systems give the following results on exactly the same unsatisfiable formulas with no empty clause.

| System | Depth one | Depth two |
| --- | --- | --- |
| Add five sound rules to a complete system | Refutations exist | Refutations exist |
| Require one extra tautology before any rule can be used | No refutation exists | Refutations exist |

For the first system the shortest depth-one refutations of the [actual random formulas][statements] have size $\exp(\Theta(n))$ with probability tending to one. For the second system the depth-one lower bound is vacuous. Both systems satisfy the theorem. The [upstream existence test][complete] allows the depth to depend on the system.

Here is an independent proof of the **depth-one** cases of both main results, including the lower bounds on distinct lines below. It does not establish the paper's result at arbitrary fixed depth. The [previous conditioning calculation](Overlap.md) asked instead whether the input has anything to refute.

## Two complete systems

Start with any [complete system][basis] on the full basis, such as the one [exhibited upstream][complete]. Add the following five [rule schemes][rules].

$$
X\Rightarrow X\lor 0,\qquad
P\Rightarrow X\lor P,\qquad
Y\lor P\Rightarrow Y\lor(X\lor P),
$$

$$
(X\lor Y)\lor P\Rightarrow Y\lor(X\lor P),\qquad
X\lor P,\ \neg X\lor P\Rightarrow P.
$$

At a complete assignment, list the $n$ literals false there, in variable order. Some input clause is false. Copy its literals in the same order and append zero. Scan the list, keeping an unprocessed clause on the left and a disjunction of the literals already scanned on the right. The third rule inserts a missing literal. The fourth transfers a matching one. When only one unprocessed literal remains, the expression already has the required form for transferring it. After that the second rule inserts any remaining literals. The result is the false literals in reverse order with zero at the end. Pair the two possibilities for the last variable and use the fifth rule to delete it. Repeating this leaves zero.

The input clauses in the theorems have distinct variables, so this also works with strict copies. There are at most $n+2$ lines per assignment before pairing, each of size $O(n+1)$, and fewer than $2^n$ pairing steps. The resulting proof has size $O((n+1)^2 2^n)$. Only disjunctions of literals and zero occur. The construction is checked in [Lean](Depth.lean#L137-L229).

For the second system make $G=1\land(1\lor1)$ an axiom and prepend $G$ to the premises of every rule of the first, including its axioms. This preserves completeness by deriving $G$ once. Substitution leaves $G$ fixed and its [depth][depth] is two. At depth one every line must therefore be a hypothesis, and no nonempty input clause can be zero. At depth two the previous proof runs unchanged after the extra axiom. [Lean checks both transformations](Depth.lean#L231-L329).

## Why a small proof cannot work even in the first system

Write $L=\log_2 n$ and let $B\ge1$ bound the number of premises of any rule in the fixed system. Take $k\ge\varepsilon L$ for a fixed $\varepsilon>0$. Count distinct input clause lists, ignoring exact repeats. Suppose their number is at most $n2^k L^c$ and that **every** set of $1\le t\le T$ distinct clauses has at least $kt/2$ variables occurring in just one clause of that set. We will use $T$ tending to infinity.

Independently fix each variable with probability $p=2^{-16-8/\varepsilon}$ to a fair bit, leaving it free otherwise. Include all [extra variables][definitions] in the proposed proof. The chance any clause loses at least $k/4$ variables is at most

$$
n2^k L^c\,2^k p^{k/4}\le n^{-1}L^c 2^{-2k}=o(1).
$$

Outside that event, each such set still has at least $kt/4$ private free variables. No set of at most $T$ clauses is unsatisfiable under this restriction. Otherwise take an inclusion-minimal unsatisfiable set, delete a clause containing a private free variable, satisfy the rest and set that variable to satisfy the deleted clause.

For a line $A$, let $\mu(A)$ be the least number of input clauses that together force $A$ among assignments extending the restriction. This exists since a sound refutation requires an unsatisfiable input. Hypotheses cost at most one. For a rule instance take the union of the forcing sets of its premises, which by soundness forces its conclusion. Thus its cost is at most the sum of premise costs. Zero costs more than $T$. The first line in [chronological order][order] costing more than $T$ has an earlier premise of cost $t$ with $T/B<t\le T$.

Every private free variable of a minimum forcing set for that premise matters to its truth value. Delete the unique clause using the variable. By minimality some assignment now falsifies the premise while satisfying the remaining clauses. Set the variable to satisfy the deleted clause. The premise must become true. Thus the line is nonconstant after restriction and mentions more than $kT/(4B)$ distinct variables.

But a [depth-one line][depth] after pushing negations is a single disjunction or conjunction of literals and constants, or a literal or constant. For each of its $w$ distinct variables choose one occurrence. Fixing that occurrence to a controlling value makes the whole line constant. Its chance of remaining nonconstant is at most $(1-p/2)^w$, even with repetitions or opposite signs. With at most $\exp(pkT/(16B))$ distinct lines, the chance **any** line above that width survives is at most $\exp(-pkT/(16B))$. Together the two failure probabilities are below one eventually. Some restriction would therefore contradict the necessary premise. This proves the lower bound on distinct lines, hence on distinct subformulas and size.

## Checking the two hypotheses

**[Sparse theorem][defs].** The degree bound gives at most $n2^k L^c/k$ distinct clauses by counting incidences. Set $T=\lfloor k/(2\max(1,q))\rfloor$. Each clause shares at most $(t-1)q$ variables with the others, so at least $k/2$ of its variables are private. The lower bound is $\exp(\Omega(k^2))$, uniformly over the stated widths.

**[Random theorem][sample].** Use $T=\lfloor 2^{-40}n/k\rfloor$. For $1\le t\le T$ put $h=kt$, $u=\lfloor3h/4\rfloor$, $x=h/n$. The probability some $t$ draw positions use at most $u$ variables is at most

$$
\binom mt\binom nu (u/n)^h.
$$

Indeed the draws are independent, and each draws distinct variables without replacement. The $h$th root is at most

$$
(em/t)^{1/k} e^{u/h}(u/n)^{1-u/h}
\le 2(e k L^c)^{1/k}e^{3/4}x^{1/4-1/k}<1/2
$$

eventually, since $k=\Theta(L)$, $k\ge8$, $x\le2^{-40}$ and $(e k L^c)^{1/k}\le2$ eventually. Summing $2^{-kt}$ over $t\ge1$ gives $o(1)$. More than $3h/4$ variables in $h$ positions force more than $h/2$ private variables. This works for distinct clauses by choosing one draw position per clause. Thus $kT=\Theta(n)$ gives the claimed exponential lower bound. Unsatisfiability holds with probability at least $1-(2/e)^n$ by the [assignment count][count]. The two events need no independence.

## Verification boundary

[Depth.lean](Depth.lean) uses the pinned shared definitions. Besides the two systems it proves the [private-variable implication and intermediate cost step](Depth.lean#L343-L397) under explicit semantic and cost hypotheses. The choice of minimum forcing sets, probability estimates, asymptotics, size accounting and identification with the two statements are written arguments. [The finite check](cores.py) tests 5,971,968 combinations of a clause set, restriction and target on three variables. It finds 1,188 minimal implications with a private free variable and checks the predicted dependence in each case. It also checks the survival estimate for fixing probability $1/4$. These small cases test two steps of the argument. The asymptotic thresholds are separate.

From this directory run the following and compare the [Lean](Depth.log) and [finite](cores.log) transcripts. The script recompiles the five imported shared modules in a temporary directory. It does not build all of Note 171.

    sh replay.sh /path/to/crypto-notes
    python3 -I -B cores.py

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/intro.tex#L13-L28
[statements]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Statements.lean#L13-L34
[complete]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Tests.lean#L22-L37
[defs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Definitions.lean#L23-L31
[count]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/tex/search.tex#L27-L31
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeDepth.lean#L21-L41
[rules]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege.lean#L56-L87
[basis]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/FregeComplete.lean#L21-L29
[order]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Derivation.lean#L10-L15
[sample]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/RandomCNF.lean#L12-L24
[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege/Definitions.lean#L8-L21
