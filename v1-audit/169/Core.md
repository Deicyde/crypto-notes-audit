# Note 169 · Can a tautology ignore part of the cylinder?

**Every site and address matters.** For each [whole constraint][groups] there is an assignment that violates it alone. Thus the [actual 3-DNF][dnf] loses tautologicity if one deletes even one of its whole-constraint literals. This rules out a shortcut through duplicate or dispensable constraints. I found no failure of [Theorem 7.3][main].

## Which parts are necessary?

Take the [paper’s parameters][params] with $b \ge 1$. Write $C$ for the width, $H$ for the top height, $A=7\mu$ and $N=2^A$. At the finer granularity of the six [named conditions][paper], keep the following, with each condition including all its quantifiers.

| Condition | Heights | Addresses |
| --- | --- | --- |
| Routing, Up | $0$ through $H-1$ | All |
| Side | $0$ through $H-2$ | All except at height zero, where only address zero is needed |
| Sum | $0$ through $H-1$ | Same as Side |
| Top | $H$ | All |
| Bottom | $0$ | One of the identical copies per column |

Keep all $N$ table constraints. This gives $C((4H-2)N+3)+N$ requirements. They are still inconsistent. Follow the [row induction][rows] from the zero lower pairs given by Bottom. Routing brings the chosen tiles to Up and Side. Overlap makes the two occurrences of each $g$ cancel, so Sum gives zero total $f$ in the next row. At the bottom both the initial address and the final address of each chosen tile are zero. Side preserves overlap through height $H-1$. On the last ascent the calculation uses only overlap *below* the top. Apply Top at the actual stage-zero buckets furnished by Up. Their initial bits select seven entries summing to zero, contradicting Tables. This argument bypasses the formal proof's final use of top-row Routing.

## Assignments isolating every retained requirement

Use the first position only in every stored bucket. Give each site an identifier and words $f,g$. A tile reads the labels here, right, above and diagonally above, wrapping columns and clamping height at $H$. Store it at its [prescribed address][addr] at every stage from $0$ to $2A$. Consecutive addresses differ at most in the allowed bit. Omitted sites still supply labels to neighboring tiles. Unspecified data are zero. These are assignments to the [actual bucket variables][meaning].

Target column $p$, height $l$ and address $a$. Setting an identifier to $a$ means setting its first $A$ bits. Let $t$ be the center of zone zero. Give every entry of table zero a fixed word $e$ of Hamming weight one, leaving other tables zero. Write $E_p$ for the row with $e$ at $p$ only. Use $J(c)$ equal to the XOR of $(E_p+E_t)(i)$ over $i<c$. Then $J(c)+J(c+1)=(E_p+E_t)(c)$ even across the wrap and when $p=t$.

* **Top.** Set $f_H=E_t+E_p$, $g_{H-1}=J$ and the identifier at $(p,H)$ to $a$. Only the top value at $p$ is wrong.
* **Up.** Use those same fields, omit column $p$ strictly above $l$, and set the identifier at $(p,l+1)$ to $a$. Only the tile just below the omission lacks a successor. Omitting the entire column instead isolates **Bottom**, counting identical copies together.
* **Sum.** For $l>0$ set $f_h=E_t$ for $h>l$, $g_l=J$ and the identifier at $(p,l)$ to $a$. For $l=0$ use $f_1=E_p$, $g_1=J$, $f_h=E_t$ for $h\ge2$. The lower pairs stay zero.
* **Side.** Set $f_h=E_t$ for $h\ge l+2$, $g_{l+1}=J$ and the identifier at $(p+1,l)$ to $a$. Flip bit $e$ in the right label's $g$ in tile $(p,l+1)$ and in the diagonal label of tile $(p,l)$. This fixes Sum, preserves Up and makes the Side premise false at $(p,l+1)$. The mismatch is exposed only at $(p,l)$.
* **Routing.** For $l\le H-2$ use the Side construction with the identifier change moved to $(p,l+1)$. Stop storing tile $(p,l)$ after stage $A$. Its missing final copy removes the Side failure, leaving only failed propagation at $(p,l,A,a)$. For $l=H-1$ use the Up construction with the identifier change moved to $(p,l)$ and stop after stage zero, before Up.
* **Tables.** For any prescribed tuple, set the selected entry in each table to zero. Give all other entries a basis bit distinct for each table. Only that tuple sums to zero. Use zero fields everywhere and choose the top center identifiers to select the tuple. The word length exceeds seven.

Thus the displayed subset is minimal and unique up to Bottom copies. Even a nonzero bottom address is individually essential via Up.

## Consequences for the encoding

Assign shared names their honest truth values. All [gate faults][dnf] vanish. Each isolated assignment leaves just the violated constraint's literal true. More generally, in any tautology satisfying [Denies][denies], evaluate its meaning substitution on each isolated assignment. Any firing disjunct must point to that unique violated constraint. Consequently at least $(C(H+1)+1)N$ distinct disjuncts are necessary. This argument makes no minimality claim for the gate faults.

Replacing all discarded conditions by true and re-encoding also preserves the [proof bound][main]. Each original group implies its weakened version, whose variable set and size can only shrink. The [same size estimates and substitution construction][sizes] therefore give a denial of the original list.

## Replay

```sh
set -eo pipefail
python3 -B core.py | diff -u core.log -
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Isolated.lean | diff -u Isolated.log -
```

[Python](core.py) checked [18,090 isolated failures](core.log) with 14 columns, height 3, seven address bits and all 128 table tuples. These reduced dimensions test local equations outside the theorem's asymptotic regime. [Standalone Lean](Isolated.lean) checks the cyclic identity and abstract injection with [standard axioms](Isolated.log). The general construction and its application to the source are hand proofs.

[params]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/formula.tex#L5-L36
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/tex/formula.tex#L38-L61
[groups]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Tautologies.lean#L41-L89
[meaning]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies/Meaning.lean#L97-L123
[rows]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies/Unsatisfiable.lean#L30-L67
[addr]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Cylinder.lean#L61-L80
[dnf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Tseitin.lean#L48-L66
[denies]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Definitions/Denial.lean#L13-L17
[sizes]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Tautologies.lean#L37-L54
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/Main.lean#L47-L71
