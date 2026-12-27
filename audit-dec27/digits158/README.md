# Note 158 · Exactly what can a fixed description see?

**The lower bound in Corollary 1.2 survives both tests.** The [earlier review](../../v1-audit/158/README.md) put the cutoff for the full Lean description field at 160001. We checked that inequality in Lean for **all** natural input lengths. We also found a sharp distinction between choosing a description for each oracle and keeping the same description for every oracle.

## Which choice comes first?

The [paper’s Lemma 11.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/tex/consequences.tex#L5-L13) starts with a circuit. Its wiring and oracle gates are fixed. A single short description must reproduce that circuit for every oracle. In [Lean’s size predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/Definitions.lean#L89-L98), the oracle $A$ is given before choosing the circuit. Accordingly, [exists_description](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage/Descriptions.lean#L35-L45) produces a description after fixing $A$.

The order matters even for a family of constant functions. Fix an input length $m$, write $n=2^m$ and $s=⌊n/m⌋$, and consider the function

$$F_A(x)=A(0^{4s+1}).$$

* **For each oracle separately**, the answer is a constant. The circuit can output a constant source. The decoder can use instruction 4 or 5, followed by zeros. At the initial empty argument list these give false and true respectively. The corresponding integers 4 and 5 fit for $m≥2$.
* **No single description works for all oracles**, even on one fixed input. In fact no program of at most $4s+1$ instructions on this machine can do it, whatever the address list. The empty oracle and the oracle containing only $0^{4s+1}$ produce identical runs and require opposite answers.

The reason is visible in the [stack transitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage/StackMachine.lean#L18-L38). The pending question starts empty. One instruction adds at most one bit, and the oracle reads the question before that instruction updates it. Two oracles agreeing on all strings through length $4s$ give exactly the same final state for every such program, including malformed ones.

**The bound $4s$ is attained by Lean’s decoder.** Repeat instruction 2 exactly $4s$ times with an empty stack, then use instruction 3. An empty pop contributes false, so the output is $A(0^{4s})$ on every input. The low base-20 digits alone suffice, with no address digits set. [The digit lemmas](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage/Descriptions.lean#L19-L33) give the corresponding integer below $20^{4s+1}$. For $m≥21$ this is within the input budget, since $20^{4s+1}≤2^{5(4s+1)}≤2^{n-1}$. This is a decoder program. A circuit admitted by the paper's size bound cannot have an oracle gate of that arity at these lengths.

Thus the [truth-table map](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage.lean#L19-L27) can depend on an oracle answer at length $4s$, but never on longer answers. If two oracles agree through that length, the whole map agrees, so the selected missing table and the resulting language at length $m$ agree as well. A change to the map alone does not prove that the selected missing table changes. The [follow-up test](../main158/README.md) forces this change at any chosen oracle length from $m$ to $4s-m$ by placing the old answer in the new image.

## Why this leaves the theorem intact

The family $F_A$ is deliberately allowed to change its circuit with $A$. It is outside the hypothesis of the paper’s fixed-circuit lemma. With a single [oracle circuit](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/tex/machines.tex#L22-L26), the traversal order and addresses depend only on wiring. Use instruction 3 for every tagged oracle gate, even at arity two or less. Use the fixed truth table for an ordinary gate. The [instruction proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage/StackMachine.lean#L55-L73) supports both choices, and the [traversal](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage/StackMachine.lean#L121-L174) then gives the same lists for all oracles. A binary oracle gate costs two in the paper and only one in Lean. The latter cost already suffices for the traversal. The example shows why a proof of this uniform statement needs the fixed wiring and tags.

The [relativized corollary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/Statements.lean#L47-L55) fixes the oracle first. For that oracle, the description of a purported small circuit places the table in the forbidden range. The [contradiction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage.lean#L50-L71) never compares two oracles. [Theorem 1.1 and the separate one-machine result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/MainTheorem.lean#L19-L31) make no assertion that one short description represents an arbitrary oracle-indexed family.

## The exact length cutoff

Put $B=m+s+2$. The complete [description count](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage/Descriptions.lean#L47-L69) is

$$B^{s+1}20^{4s+1}=20B(160000B)^s.$$

[Cutoff.lean](Cutoff.lean) proves that this is at most $2^{2^m-1}$ **if and only if $m≥160001$**. Within the paper’s range $1024≤m≤160000$, the leading address place alone exceeds the whole budget. Even allowing arbitrary unused instruction digits cannot fix a nonzero last address. For example, a chain of $s$ binary AND gates can use the first input twice and then once more per gate. The literal traversal pushes its address, 2, exactly $s+1$ times. The chain still computes just the first input.

The proof uses integer arithmetic. For $m≥16$, $s≥2m(m+2)$. If $m≤160000$, taking $t=⌊s/m⌋$ gives $(160000B)^t≥2n^t$. At least $m$ such blocks fit in $s$ factors. For $m≥160001$, $2m(n-160000B)≥160000B$, so $n^{2m}≥2(160000B)^{2m}$. At least $m+1$ of these blocks fit and $20B≤n$. Both estimates follow from the same scaled Bernoulli inequality. The smaller natural lengths are handled separately.

This sharpens the [disclosed sufficient threshold](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000158-range-avoidance-ma-oracle/lean/README.md#L49) of 640000 for the code used by Lean. In the downstream proof, only the bound used to recover the integer from its bits needs changing. The paper’s separate code fits from 1024. We have no lower bound of 160001 on the length where the actual named language first has high circuit complexity.

## Reproduction and scope

With Lean 4.34.1, Std and Python 3.10 or later, run from this directory with an absolute path to the source checkout.

```sh
sh replay.sh "$SOURCE"
python3 -B ../../v1-audit/158/check.py | diff -u ../../v1-audit/158/check.log -
```

The [runner](replay.sh) rejects warnings and placeholders and compares [19 axiom reports](expected.log). The [extractor](extract.py) takes the upstream machine through its idle-step proof from Git, spelling the naturals as `Nat` and supplying each language by its Boolean membership function. [Answers.lean](Answers.lean) proves the bound on all lists, the attaining list and both quantifier claims. The length check separately proves the exact integer inequality, the last-digit obstruction and the bound for the opcode field. Relating the lists to the mixed-radix digits, analyzing the circuit traversal and applying the results to the missing table are written arguments. We also reproduced the earlier [finite checks](../../v1-audit/158/check.log). The full upstream development was not rebuilt.
