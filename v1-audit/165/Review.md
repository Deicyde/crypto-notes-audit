# Note 165 · Does the separation need every integer deadline?

**No. A single exponent, 3, and power-of-two deadlines suffice for Theorem 1.1.** There is a real difference between the calls in [the original Lean proof][call] and the range promised by [the paper’s Theorem 1.3][paper]. If the hierarchy machine has constant $K_0\ge1$, every call at $(2K_0+1)n^2$ has an odd divisor greater than one. None is covered by that promise. The [actual Lean speedup][speed] covers them all. This review tests whether the stronger range is essential.

## The implication we need

Use the library model throughout. For each source machine $U$, fix one verifier $V$ and constants $C,K$ before seeing any input or deadline. For every legal input of length $n$ and every power of two $t$ between $n$ and $n^3$, suppose

$$
U\text{ outputs }[1]\text{ by }t
\iff
\exists y\ \forall u,\quad V(x,t,y,u)\text{ outputs }[1]\text{ by }Km.
$$

Here $m=\lceil Ct/\log^*t\rceil$, $y$ has exactly $m$ words and $u$ ranges over all words of the verifier on that input. The same $y$ must work for every $u$. This hypothesis retains the time limit on success. It does not assume that a failing test halts, or impose a separate width condition. [Finding 16](Width.md) addresses width for the verifier that is actually constructed.

This much implies the [stated separation][sep]. In particular we do not have to translate the paper’s power-of-two promise into the full all-deadlines speedup.

## Where a simple rounding argument fails

An arbitrary machine that first accepts at step 10 misses a deadline of 9 and meets one of 16. A change of deadline can change the language. The proof below only recovers the answer of a total machine *after* its known time bound, as in [the paper’s proof][proof].

For any natural number $a$, use

$$
q_a(n)=\min\{2(a+1)n^2,n^3\},\qquad t_a(n)=2^{\lfloor\log_2 q_a(n)\rfloor}.
$$

For all input lengths $n\ge2$, we have $2n\le q_a(n)<2t_a(n)$ and $t_a(n)\le q_a(n)$. So the call always qualifies, even at short lengths. For $n\ge 2(a+1)$ the first term attains the minimum, giving $t_a(n)>(a+1)n^2$. The cap avoids any need to ask the verifier about an ineligible deadline. Multiplication, minimum and [the doubling routine][doubling] compute this schedule within the length budget.

Under the contrary assumption that every nondeterministic linear-time language is eventually easy, apply [the two quantifier eliminations][remove] to the predicate with deadline $t_a(n)$. The first searches for a failure of bounded acceptance, which includes a timeout. The second searches for one certificate with no failure. The argument never uses an answer of zero on an unsuccessful test.

To check the running time, set $s=\lfloor\sqrt{\log^* n}\rfloor$, $m_1=\lceil Ct_a(n)/\log^* t_a(n)\rceil$ and $m_2=(m_1+n)(s+1)$. Only the constant in [the quadratic bound][cost] changes. Since $s^2\le\log^* n\le\log^* t_a(n)$,

$$
m_2s\le 2\big((C+1)t_a(n)+n^2\big)
\le 2\big(2(C+1)(a+1)+1\big)n^2.
$$

The same uniform small-time estimate for the second elimination gives a decision in $o(n^2)$ time for **acceptance by the new deadline**.

Finally take the [hierarchy decider][call] and $a=2K_0$. Its output bit is already fixed by $K_0 n^2+K_0\le(a+1)n^2$. Choose the length in the hierarchy contradiction above both the original thresholds and $2(a+1)$. On that entire length the new predicate gives the correct bit. This is enough for the contradiction. Short lengths do not require any agreement with the old predicate.

## Checks and limits

Run **python3 -B deadlines.py** and compare [the output](deadlines.log). The [integer check](deadlines.py) covers 65,919 pairs with $2\le n\le512$ and $0\le a\le128$. It includes both sides of the cutoff and the late-acceptance example. It also checks the displayed quadratic bound for six certificate constants per pair. To compute [the iterated logarithm][star] exactly, use the integer thresholds $1,2,4,16,65536,\ldots$ obtained by repeated exponentiation of two. Testing membership below a threshold is unchanged by replacing the argument by its ceiling, so each logarithm can be rounded up before the next step. These checks test arithmetic only.

The [Lean proof template](Deadline.lean) proves the implication from the restricted hypothesis to the upstream proposition **Separation**. The [assembler](assemble_deadline.py) reads the unchanged quantifier eliminations and reusable parts of the final argument from the pinned source. It checks the substitutions in the quadratic estimate. The compiled file checks that the upstream speedup, all-deadlines subquadratic simulation, hard-language result and separation are absent from its environment. The [seven reports](Deadline.log) use only propositional extensionality, classical choice and quotient soundness.

To reproduce, set SOURCE and AUDIT to the absolute paths of the pinned checkout and this audit, respectively. Use Lean 4.34.1.

~~~sh
cd "$SOURCE/notes/000017-index-of-encryption-and-complexity-notes"
lake build RamLinearTime.Statements RamLinearTime.Separation.Padding Shared.Complexity.WordRAM.Hierarchy
out=$(mktemp -d)
python3 -B "$AUDIT/v1-audit/165/assemble_deadline.py" "$SOURCE" > "$out/Check.lean"
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true "$out/Check.lean" > "$out/result.log"
diff -u "$AUDIT/v1-audit/165/Deadline.log" "$out/result.log"
~~~

This run reused previously built upstream dependencies. The conditional proof does not establish the speedup premise itself or a new comparison between the library and in-memory models.

[star]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Definitions.lean#L21-L25
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/intro.tex#L27-L33
[proof]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/tex/separation.tex#L34-L42
[sep]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L14-L16
[speed]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Statements.lean#L33-L44
[doubling]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Programming/Subroutines.lean#L28-L43
[remove]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L32-L83
[cost]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L86-L129
[call]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean#L133-L164
