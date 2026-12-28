# Note 160 · Starting with a universal quantifier

**The same lower bound holds even if the solver only has to handle formulas starting with ∀.** The [earlier audit](../strict160/Recheck.md) proved it on an existential-first family. That settles the [paper’s remark](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L31-L37), which allows both orientations. The new check settles the other orientation separately. This is an extension of [finding 92](../../note-160-strict/README.md) and leaves [Theorems 1.3(b) and 10.3(b)][numbered] intact.

## Six bits suffice

Take **any** word in the previous [Sparse](../../note-160-strict/Sparse.lean#L15) family. Its [strict promise](../../note-160-strict/StrictBound.lean#L16-L21) and [padding](../../note-160-layout/PaddedFormat.lean#L15-L23) give a closed formula of length m bits with a single unused existential binder added outside it. The result has length L = 4B + 11, where B ≥ 16(m+1). The [old padding exponent](../../note-160-layout/FreshPadding.lean#L18-L31) is r = ⌊(4B + 3 − m)/2⌋. Set u = ⌊B/2⌋ and v = r − u − 5. Replace ∃ on the name 2ʳ by ∀ on 2ᵘ followed by ∃ on 2ᵛ.

[Lean checks](SixBits.lean#L73-L147) m ≤ u < v. Both binary names have encodings longer than the entire unpadded formula, so neither occurs among its binders. Closure rules out any other name in its matrix. The [original definition][semantics] permits unused binders. Lean checks closure, truth in both directions, strict alternation and width at most three using that definition. A convention requiring each bound variable to occur, or bounding the names, could change this argument.

The [exact encoding](SixBits.lean#L18-L71) gives these two prefixes, followed by exactly the same bits. Here `(10)^u` means u repetitions of `10`.

```text
∃    111010  (10)^u  10101010
∀∃   111100  (10)^u  11000110
```

Two positions change on the left and four on the right. Only L is needed to locate them. The [transfer theorem](SixBits.lean#L149-L165) proves equal length, distance six and a left inverse on Sparse. Its [image](SixBits.lean#L167-L203) is disjoint from Sparse. It still has lengths 2ʲ + 11 and a common prefix at each length, leaving a suffix of length s with 4(level(L)+1)s < L for the [same level function](../../note-160-layout/Thin.lean#L15-L16).

## Why the running time survives

[One multitape machine](SixBits.lean#L223-L275) computes the replacement in linear time on all raw strings. It prints the new prefix from the length, drops that many bits and copies the rest. The theorem about six changes applies only to promised inputs. Composing this machine with the [previous printers](../../note-160-strict/Sparse.lean#L43-L95) preserves the exact length schedule and their time exponent. This happens **before** the [general RAM argument](../../note-160-layout/DomainStage.lean#L94-L122). It requires no procedure to compute either layout function.

Fix 0 < ε < 1/3, a machine, a minimum length M and a constant C. For D = C⌈L^(4/3−ε)⌉ + C, [Lean proves](SixBits.lean#L278-L318) the following failures on universal-first image words of length L ≥ M.

* A multitape machine has no correct first output bit at any step through D on some such word. It need never halt.
* For a [uniform processor][processor] with any fitting layout and subpolynomial word width, the state bit is wrong at some step **at or after** D on some such word. This violates [stability][stable]. The incorrect step can be later than D.
* A fixed textbook word RAM with subpolynomial width fails to [halt with the correct singleton output][word] by D on some such word, given one input bit per word and no random words.

The witness can depend on all these choices. The result gives unbounded failing lengths and makes no frequency claim. It does not pair failures of the same machine on two words six bits apart.

## Replay

With Lean 4.34.1, set AUDIT to the absolute path of this audit checkout and start in the pinned upstream checkout.

```sh
SOURCE="$PWD"
cd notes/000017-index-of-encryption-and-complexity-notes
lake exe cache get
lake build SizeDepth.LowerBound SizeDepth.RAM.Textbook SizeDepth.Statements
lake env sh "$AUDIT/audit-dec27/universal160/replay.sh" "$SOURCE"
```

The [runner](replay.sh) first rebuilds the 21 audit prerequisites and compares the [130 earlier reports](../../note-160-strict/expected.log). It then checks [11 new reports](expected.log). This pass compiled the extension twice against the checked dependencies retained from the [previous replay](../strict160/Recheck.md#reproduction). The second run enabled the default linters and treated warnings as errors. Both outputs matched. The 21 earlier modules were reused from that replay, so the combined script was syntax-checked only in this pass.

[numbered]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L39-L62
[semantics]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L85-L106
[processor]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L132-L158
[stable]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L29
[word]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean#L81-L94
