# Note 153 · How many answers must the walk remember?

**Theorem 1.1 survives this check.** The [paper][paper] allows $4k+2$ simultaneous answers. [Lean][walk] allows $4k$ and changes the input condition. A direct proof using the pinned definitions needs only **$k$**. For finite coordinate sets and alphabets, this is an exact criterion for the abstract labeling step.

## What changes at a leaf?

The [paper][leaf] fixes two endpoints. For each pair of vectors $a,b$, some edge between those endpoints is violated. Parallel edges can have different colors. [Lean][labels] fixes one violated edge after seeing $a$, before seeing $b$. One cannot simply exchange those quantifiers. The [formal construction][conflict] supplies the fixed edge. We verified a condition covering the paper’s leaf rule on the colored graph. Even the endpoint pair may depend on $a$, and the violated color may depend on both vectors.

## An independent walk

Vectors take values in an additive abelian group. A cube fixes some coordinates and leaves the others free. A width-$k$ DNF is a union of cubes fixing at most $k$ coordinates each. In the [strategy][strategy], one may forget answers and request new ones up to capacity. For each individual constraint some completion must satisfy it. Different constraints can use different completions.

At a gate with labels $P,N$, keep one $a\in P$ and a cube fixing $b$ on $S$ contained in $N$. Keep permitted answers $(a+b)|_S$, with $|S|\le k$. The output allows $S=\varnothing$. At OR, follow $a$ to a child. The entire negative cube passes to that child.

To swap sides, pick a cube in $P$ fixing $a$ on $T$, with $|T|\le k$. **Forget everything outside $S\cap T$ before asking for $T$.** For the returned answers $z$, set $b'=b$ on $S$ and $b'=z-a$ elsewhere. Then $b'\in N$ and $b'+a=z$ on $T$. This reverses roles, so we can descend through AND by swapping twice. At a leaf, choose the constraint supplied for $a$. A completion $w$ satisfying that constraint gives $w-a$ in the negative cube, contradicting the leaf rule.

For the actual [edge predicate][edge], group all colors joining one pigeon and one hole into a single constraint. When both open endpoints are held, a violation would already force that individual edge. If either is free, assign the same color to both. Then they agree on every parallel edge. At the closed hole only the pigeon matters. A held pigeon cannot select a closed edge. A free pigeon can choose a color leading elsewhere, since even a one-answer strategy has to answer that pigeon. Thus $k\ge1$ suffices for grouped constraints too. The [size hypothesis][design] gives $m\ge90(d+1)$, so both $\lfloor(2m-1)/(40d)\rfloor$ and $\lfloor 2m/(40d)\rfloor$ are positive. In the [paper's application][application], a pair that supports no edge forces at least one empty label, already excluded by the walk.

The paper omits the closed coordinate. To use the formal argument, pull each label back along the map that drops this coordinate. Each cube keeps its width and projection commutes with addition. Allow an answer set exactly when its restriction away from the closed coordinate belongs to the paper's family. The extra answer is arbitrary and retained while held. The paper's condition (c) handles every fully held edge. The same color and open-hole choices above handle the others. This gives the required per-constraint completions.

[Lean's strategy][exists] therefore has capacity to spare. The walk is invoked in [the size bound][size], applied to [the graph construction][design], and passed to [both main conclusions][main]. This check gives no improved circuit-size exponent.

## Why the abstract criterion is exact

On finite coordinates and a finite alphabet, a strategy of capacity $k$ exists exactly when no circuit admits such width-$k$ labels. Repeatedly delete partial assignments of size at most $k$ if they force one violation, have a deleted restriction, or have some larger allowed domain on which every extension was deleted. Use the preceding round for each deletion. The survivors form a strategy if the empty assignment survives. Every strategy survives by induction.

For each deleted assignment on $S$ and each decomposition into two partial vectors $p+n$, build a finite gate tree with root labels the respective cubes. A forced violation gives an input. A deleted restriction gives a unary OR above its tree, since both cubes shrink. For a failed extension to $T$, take an OR over extensions $p'$ of $p$ to $T$. Each child is an AND with labels the cube of $p'$ and the original cube of $n$. Its children are the earlier trees for every $p'+n'$ as $n'$ extends $n$ to $T$. The two covers and inclusions follow directly. Deletion of the empty assignment gives both full output labels. The abstract input rule allows one dummy input variable throughout.

Sharpness follows already on $k$ binary coordinates, $k\ge1$, with a constraint forbidding each individual full vector. At capacity $k-1$ every remembered assignment can avoid each single forbidden vector. At capacity $k$ no full answer is legal. This establishes sharpness only for the abstract implication.

## Reproduction and limits

[Walk.lean](Walk.lean) proves the forward implication and the grouped-edge result. [extract.py](extract.py) checks the upstream files against the pin before including their relevant declarations. With Lean 4.34.1 and the [pinned Mathlib][mathlib] dependencies on `LEAN_PATH`, run from this directory with `SOURCE` set to the pinned checkout.

```sh
python3 -I -B extract.py "$SOURCE" | lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DwarningAsError=true --stdin
python3 -I -B games.py
```

The [axiom report](Walk.log) lists only the standard three axioms. The converse above is a written proof. [games.py](games.py) independently closes all DNF label pairs under the gate rules and deletes partial assignments. For each width 0, 1 and 2, the 168 antichains of maximal bad sets represent all 65,536 constraint families on two bits. [No comparison disagreed](games.log). This is a local proof check with compiled dependencies. The full upstream build and earlier tracking estimates are outside this check.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L28-L42
[leaf]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L57-L70
[walk]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Walk.lean#L36-L85
[labels]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Walk.lean#L19-L32
[conflict]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Labeling.lean#L121-L125
[strategy]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Liar.lean#L16-L32
[edge]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Pigeons.lean#L26-L29
[design]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/BlowUp.lean#L54-L80
[exists]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Strategy.lean#L148-L174
[size]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Labeling.lean#L94-L114
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/LowerBound.lean#L37-L61
[mathlib]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lakefile.toml#L10-L13
[application]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L195-L197
