# A six-bit limit on the chain argument

Let $i$ count ones among the first four bits and $j$ among the last two. Use the two threshold gates

$$
g=[i+j\ge2],\qquad f=[i-j-6g\ge-3].
$$

These direct inputs and earlier-gate weights fit the [paper's circuit definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000147-parity-threshold-circuit-size/tex/intro.tex#L7). Both layers have width one. A common orientation would give at most $(1+1)^2-1=3$ changes along each maximal chain in that orientation.

**Every orientation admits a maximal chain with at least four changes of the output itself.** For example, starting at zero, flip coordinates $0,1,2,4,3,5$ in that order. The output sequence is $1,1,0,1,0,1,0$. [Masks.lean](Masks.lean) gives an ordering for each of the 64 starting masks. The kernel checks that each list has length six, contains all six coordinates and yields at least four changes as those bits toggle. Any global input flip mask simply chooses the starting vertex.

This rules out extending that particular chain bound to arbitrary signs by choosing a better orientation. The circuit agrees with parity on only 42 of 64 inputs. The common-orientation optimum at these parameters is $32+10+10+5=57$, so the example leaves the unrestricted agreement question open.

Replay with Lean 4.34.1 and compare to [Masks.log](Masks.log).

```sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true -Dpp.fullNames=true -R . Masks.lean
```
