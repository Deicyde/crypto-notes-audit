# Note 187 · Can the answer machine and its cutoff both be uniform?

**Recheck of [finding 17](../../FINDINGS.md).** Allow arbitrary finite incoming RAM programs to succeed at just the size being tested. One can make the answer program independent of the incoming program. One can also make the cutoff independent of it. Requiring **both at once** would give an unconditional worst-case algorithm at the stated exponent. The distinction holds even for incoming machines with the smallest word width and no random instructions.

This concerns a possible strengthening of the [formal reduction][reduces]. [Theorem 1.1][main] itself assumes a single solver with eventual constant success. It does not claim the strengthening. The [paper’s procedure][paper] has access to its oracle, and its cost counts calls at the stipulated price. A single *standalone* machine below gets neither an oracle nor a solver as input.

## The three quantifier orders

Fix $0<\varepsilon<1$, $0<\varepsilon'<\varepsilon/6$ and the integer range parameter $c$. For worst-case size $N$ use $n=\lfloor N^{1/3}\rfloor$. Call an incoming program $A$ eligible at $N$ when it meets the [time and output requirements][cost] at this $n$ alone, with time $\lfloor n^{2-\varepsilon}\rfloor$ and [random-list search][search] success at least $1/17$. Include its word-size factor as part of the program. Require an answer machine $D$ to run within $\lfloor N^{2-\varepsilon'}\rfloor$ for every $N$ past a cutoff $L$. At any such $N$ at which $A$ is eligible, $D$ must decide [one-list worst-case 3SUM][decision] on every input with probability at least $2/3$.

| Order of choices | Consequence |
|---|---|
| One $D$, then each $A$ gets its own $L_A$ | Follows from the [bounded description result](../programs187/README.md). |
| One $L$, then each $A$ gets its own $D_A$ | Also follows, by handling finitely many extra lengths directly. |
| One $D$ and one $L$ for every $A$ | Equivalent to solving worst-case 3SUM at that cost and score for every sufficiently large $N$ with no assumption about average-case algorithms. |

The equivalence in the last row holds separately with score $1-N^{-5}$ on both sides. That score and $2/3$ are kept distinct. With the $2/3$ score, the last row for every choice of the parameters would imply that the [worst-case infimum][wedge] is at most $11/6$, by taking $\varepsilon'$ arbitrarily close to $1/6$ from below. It would not give a machine attaining the endpoint.

## A time-bounded success at every large length

The [RAM instruction list][ram] can have any finite length. A register holds $w$ bits, but the program counter and the target of a conditional jump are natural numbers. Instruction fetch takes one step even when the target exceeds $2^w$. The [clock][machine] charges steps, with no charge for the number of instructions that the program contains.

Fix a table sending each string of $m$ bits to $k$ output bits. It can be arbitrary. Use one branch per prefix. At each branch load the address of the next input bit, read it, and jump to the zero child if it is zero. The one child immediately follows. At a leaf, load and print each output bit, then jump past the program using register zero, which stays zero. The input header is skipped. This costs exactly

$$3m+2k+1\text{ steps on every path},\qquad
3(2^m-1)+(2k+1)2^m\text{ instructions in the program}.$$

[Table.lean](Table.lean) compiles the tree and proves the time and output guarantee on the upstream RAM for **all** coin tapes. The proof tracks absolute jump positions, proves that fixing the final halt address leaves the layout length unchanged, and checks that larger time allowances preserve the output. No table is assumed to be in memory. Already at factor zero the word length fits every data address because the input has $m+1$ words. Only the program text is large.

For the [integer encoding][encoding], let $m=n\,\mathrm{size}(2n^3)$ and $k=1+3\,\mathrm{size}(n-1)$, where size is the number of binary digits with size zero at zero. At each valid input put the [first increasing zero triple][triple] into the table if one exists and the absent answer otherwise. Invalid strings can map to the absent answer. The program succeeds precisely on lists containing a solution. The [source proof][prob] gives probability at least $1/17$ for $n\ge200$. The cost is $O(n\log n)$, eventually within the required time for every fixed $\varepsilon<1$. This argument does not extend to $\varepsilon=1$, where the [input probe obstruction](../probes187/README.md) applies.

Thus at each sufficiently large $N$ there exists an eligible program. A common answer and common cutoff yield the required answer on **every** such $N$ by choosing that program in the guarantee. Conversely an unconditional answer works regardless of eligibility. This is the implication checked by `common_iff`. The program chosen to trigger the guarantee may vary with $N$. The answer cannot.

### Even a common incoming time cutoff does not prevent this

For a chosen exceptional size $s$, dispatch on the header $n$ by comparing it successively with $0,1,\ldots,s$. At comparison $t$ we already know $n\ge t$, so $t$ fits even in the shortest words. Use subtraction and a zero test. Jump to the table at equality with $s$. For each smaller equality print its hardwired absent answer. On falling through, print one zero, then three zeros per binary digit of $n-1$ by repeated division by two. The division case has $n>s\ge200$. This gives a legal answer at every size. There are at most $n+1$ comparisons even when $s$ is enormous. All branches therefore fit $O(n\log n)$ with a constant independent of $s$. These machines have a common eventual time cutoff and each succeeds at exactly one size. Requiring eventual **success** from one incoming machine is a different condition.

## Why either choice can be shared separately

For a fixed finite incoming program its description eventually fits the logarithmic allowance in [the earlier construction](../programs187/README.md). Its constant score also exceeds the required inverse power eventually. That construction gives a single $D$ with a program-dependent cutoff.

For the reverse order choose $\varepsilon'<\varepsilon''<\varepsilon/6$. Take the common answer from the same construction at the faster exponent $2-\varepsilon''$. Given $A$, choose a finite $J_A$ beyond the threshold where this answer covers $A$. Prepend the increasing header tests for $N=0,\ldots,J_A$. On equality dispatch to an exact table for the **worst-case** decision problem at that $N$. Each such table costs $O_c(N\log N)$ steps on large inputs, independently of its position in the code. Otherwise run the original answer.

Place the prefix first, then the tables, then the original answer, with a jump over the tables on fallthrough. Redirect table exits past the whole program. Relocate all jumps in the original answer by its starting address. The header test uses fresh registers, leaves input, memory, output and coin tape untouched, and keeps the answer machine’s word factor. Its $O(N)$ steps and the faster answer time fit $\lfloor N^{2-\varepsilon'}\rfloor$ past a threshold independent of $A$ and $J_A$. So the cutoff can be common when the answer code is allowed to depend on the incoming code.

## Reproduction and limits

With elan and Lean 4.34.1, run from this directory

~~~sh
sh replay.sh /absolute/path/to/crypto-notes
~~~

The [runner](replay.sh) rebuilds the exact WordRAM module from Git at the pinned commit. The [eight dependency reports](expected.log) cover the finite compiler, its run and the logical equivalence given eventual availability. The table instruction count, connection to the probability and encoding, asymptotic estimates and finite dispatches are written arguments. The two positive rows use the previous written reduction. This recheck neither constructs an unconditional fast 3SUM algorithm nor refutes the stated main theorem.

[reduces]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L107-L114
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L18-L26
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/tex/statement.tex#L5-L9
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L65-L79
[search]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L92-L100
[decision]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L40-L49
[wedge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Statements.lean#L45-L52
[ram]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L29-L94
[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean#L25-L48
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Algorithms.lean#L34-L60
[triple]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Definitions/Problems.lean#L11-L19
[prob]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000187-3sum-worst-to-average/lean/AverageThreeSum/Wedge/OneInSixteen.lean#L108-L125
