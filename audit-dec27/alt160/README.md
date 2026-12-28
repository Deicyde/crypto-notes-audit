# Note 160 · What if the RAM generator only works on valid calls?

**The restricted QBF lower bound still holds.** There is a difference between the processor records admitted by Lean and the information the paper requires a uniform algorithm to compute. A change confined to invalid start arguments preserves every legal execution. [Legal.lean](Legal.lean#L187-L221) proves the transfer from a generator promised only on valid calls through to the earlier strict-input lower bound. It imports the pinned RAM definitions and the [promise proof](../strict160/PromiseUse.lean).

[Finding 92](../../v1-audit/160/Review.md) concerns the extra [remark on strict alternation and three literals][remark]. The [paper's definition][qbf] gives QBF an arbitrary prefix, so neither [numbered conclusion][numbered] requires the strict promise. The original [agreement premise][agree] would need correctness on all closed formulas. This check uses the [repaired reduction](../strict160/Recheck.md), which only needs correctness on the restricted inputs. It examines the RAM hypothesis, independently of the shape of the formulas.

## A gap in the direct application

[Definition 10.2][paper] gives the generator a positive width $w$ in unary, the name of a map and the arguments. Its start map is required for $1\le k\le w$ and $\lceil n/k\rceil<2^w$, where $n$ is input length and $k$ is input bits per cell. The other four maps must work on every state or data word of width $w$.

[Lean's IsUniform][lean] asks one machine for all five outputs together on every tuple $(w,s,d,n,k)$, **including width zero and inputs too long to fit**. It allows polynomial space in the encoded tuple length. Although all actual layouts fit, the [original composition][compose] and [sparse simulation](../../note-160-layout/DomainTrial.lean#L35-L58) form runs on incorrect guesses as well. They cap $k$ by $w$, which does not ensure fit. For example $w=k=1,n=2$ passes that cap but needs two input cells when only address 1 is available. [The instruction lemma][maps] requires a generator covering these intermediate arguments. Dropping its hypothesis without arranging how such calls are answered would leave a proof obligation.

This distinction is genuine for a **fixed total record**. For any set $S$ of naturals, modify only the start map on illegal inputs, giving its low bit the value $[i\in S]$ at $(w,n,k)=(1,i+2,1)$. All legal queries keep their previous answers. If every such record were uniform in Lean, different sets would require different Turing machines, since a halted output on one query is unique. There are only countably many machines. [Lean proves the strict implication failure](Legal.lean#L224-L274) by starting with an existing uniform processor. These extra answers can carry no information into a fitting run.

## Why the lower bound transfers

1. [OnLegal](Legal.lean#L15-L37) requires one joint generator on all legal tuples and a space bound $(w+1)^c$. This is the paper's call domain with the five answers grouped together. For the paper-to-joint translation, run the five requested computations in sequence on their respective arguments. Conversely request the whole tuple, using dummy state and data zero for a start query or $(n,k)=(1,1)$ for an ordinary query. The [tree code][encoding] permits conversion between fixed-width words and binary numerals by adding or dropping leading zeroes and reversing digit order. These conversions use $O(w)$ space. Grouping and ungrouping the external calls is a mathematical argument.
2. [The checked bounds](Legal.lean#L39-L101) on a legal query and reply are $2w+1\le |\mathrm{query}|\le22w+9$ and $|\mathrm{reply}|\le20w+9$ bits. In particular $n\le k(2^w-1)<2^{2w}$. This recovers the paper's width-based polynomial from Lean's code-length polynomial. It also bounds the output used in the [polynomial-space simulation][space].
3. [Clean the query](Legal.lean#L103-L174) before invoking the promised generator. Leave legal calls untouched. At positive width replace an illegal $(n,k)$ by $(1,1)$, retaining $w,s,d$. At width zero, query a fixed legal tuple and return the unique five zero-width words. The validity check is polynomial-time in the full query length even for a huge invalid $n$ because it uses binary arithmetic. [The extension](Legal.lean#L178-L208) is uniform on the full Lean domain. It leaves the four instruction maps unchanged. On each fitting input its run agrees with the original processor in **state and all memory at every step**.
4. Apply [the earlier stability obstruction](../strict160/PromiseUse.lean#L56-L66) to that extension, then substitute the original run. For every $0<\varepsilon<1/3$, every minimum length $M$ and time constant $C$, there is a closed, strictly alternating input of length $n\ge M$ with at most three literals per clause and a wrong state bit at **some** step $t\ge C\lceil n^{4/3-\varepsilon}\rceil+C$. Either starting quantifier is allowed in this promise. The layout must fit and the word width must be subpolynomial. The proof requires no construction procedure for the width or packing schedules. In particular it covers the [paper's Theorem 10.3(b)][main].

No speed or correctness is assumed on off-promise formulas. The generator is still required on **every valid tuple**, including states that a particular input never visits. This does not prove a bound with only a reachable-state generator, or a bound for nonuniform processors.

## Reproduce

Use Lean 4.34.1 with the [prior project prerequisites](../strict160/Recheck.md#reproduction). With AUDIT set to this audit checkout and SOURCE to the pinned upstream checkout, run from the upstream Note 17 project directory

```sh
lake env sh "$AUDIT/audit-dec27/alt160/replay.sh" "$SOURCE"
```

The default runner rebuilds the earlier audit modules with their original linter settings before checking this extension with default linters. With those exact modules including `PromiseUse` already on `LEAN_PATH`, `USE_CACHE=1` rechecks only the extension. We used retained prerequisites from the earlier replay and compared the local promise proof and sparse source with the public files. [Expected](expected.log) and [fresh](verified.log) reports cover the new file, with warnings as errors. We did not rerun the full prerequisite build in this pass.

[remark]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L31-L37
[qbf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/qbf.tex#L7-L11
[numbered]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Statements.lean#L39-L54
[agree]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound/Reduction.lean#L53-L58
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L22-L29
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/Definitions.lean#L110-L158
[compose]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Composition.lean#L154-L175
[maps]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/Instructions.lean#L87-L109
[encoding]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean#L93-L147
[space]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Machines/PSPACE.lean#L57-L66
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000160-circuit-size-to-depth/tex/ram.tex#L33-L40
