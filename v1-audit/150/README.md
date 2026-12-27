# Note 150 · Which cubic does the proof cover?

**Finding 105 · Theorem 1.2 survives.** The paper and Lean choose different polynomials for the fixed-depth result. The [project documents the change][diff]. Its size is surprising. Even after the best permutation of the inputs, the two polynomials disagree on almost half the inputs. We also recovered the bound for the paper’s own choice, including its strict inequality before rounding. The theorem [asks for existence][intro] at each fixed depth, so both constructions qualify.

## Measuring the difference

Write $m=n-\lceil n^{0.99}\rceil$, $R=(m\log_2 m)^{1/(D-1)}$. The [formal witness][main] uses [the ceiling of $R$][r]. The [paper][depth] takes $r=500(s+4)$ for the largest positive integer $s$ such that

$$m\ge M(s)=r[1+20\ell(10k)^{D-3}],\quad k=s+3,\quad \ell=\lceil 50k/\log_2 r\rceil.$$

For fixed $D\ge3$, the right side increases since $(s+3)/\log(500(s+4))$ increases. It grows as $500000\cdot10^{D-3}\,s^{D-1}/\log_2 s$. Indeed $500\cdot20\cdot50=500000$. Since $M(s+1)/M(s)\to 1$, we have $m\sim M(s)$ and $\log m\sim(D-1)\log s$. Thus

$$\lim (r/R)^{D-1}=\frac{50^{D-2}}{100(D-1)}.$$

The ratio $r/R$ tends to $1/2$ at depth three and to a constant above one at each larger depth. Here depth three refers to Section 11 instantiated at $D=3$. Theorem 1.1 has its own witness.

Each [polynomial][def] has one input bit per pair of groups in the same block. There are $E(u)\sim u^{1.9}/2$ such bits for $u$ groups, by counting pairs in full blocks of size $h=\lceil u^{0.9}\rceil$ and the one possible partial block. Both layouts fit eventually since $u=O(\sqrt{m\log m})$ and even $uh=o(n^{0.99})$.

**Allow any permutation, including swapping coefficients with ordinary variables.** Let $u>v$ be the two group counts. At least $E(u)-E(v)$ of the larger layout’s coefficient positions are either unused by the other layout or ordinary inputs to one of its $v$ group parities. Give these positions $v+1$ labels accordingly.

1. Pick two edges with the same label. Flipping both coefficient bits preserves the other polynomial. In the larger layout it changes the answer exactly when the two endpoint products differ.
2. Discard all edges touching any endpoint just used. This removes at most $4(h-1)$ edges. Repeat while more than $v+1$ edges remain. This gives at least $t=\lceil(E(u)-E(v)-v-1)/(4(h-1))\rceil=\Omega(u)$ tests for large $m$.
3. Group parities of the larger layout are independent fair bits. Two distinct edges sharing a vertex give different products with probability $1/4$. Disjoint edges do so with probability $3/8$. Tests use disjoint sets of groups, so all fail with probability at most $(3/4)^t$.
4. On every input with a successful test, flip the first successful pair in a fixed ordering. This preserves all test outcomes and exchanges agreement with disagreement. Therefore the fraction of inputs giving different answers is within $(3/4)^t/2$ of $1/2$.

For instance, at $D=4$ and $m=2^{48}$ we get **511,000 versus 238,174 groups** and at least **46,532** independent tests. The [integer check](witnesses.py) also counts distinct cubic monomials using the lengths of the groups. All [six comparisons](witnesses.log) differ. The finite checks concern layout only. They need no assumption about where the asymptotic circuit bounds start.

## Does the paper’s own lower bound follow?

The direct [formal estimate][lower] yields $2^k\le8(S+m+2)+1$ for circuit size $S$. With $k=s+3$ this alone allows $S=2^s$. We checked the step before that estimate loses its constant.

* Choose the [single coefficient vector][wide] good for **all** disjoint surviving sets and all fixed parity offsets. Fixing these coefficients [cannot increase size][fix]. Suppose the remaining circuit has fewer than $B=2^k$ gates.
* With $d=D-3$, the [shared switching bound][switch] at $p=1/(10(10k)^d)$ gives failure probability at most $S/(2B)<1/2$ for all wires through depth $D-2$ together. The [group failure bound][survive] is at most $r\exp(-\ell/4)=o(1)$ because the expected number left in each group is at least $2\ell$. A common good restriction exists, as in the [formal restriction argument][res].
* The [correlation bound][corr] on the restricted cube is $2^{-r/500}=1/(2B)$ for every width-$k$ CNF. The empty CNF gives both output values mass at least $(1-1/(2B))/2$. By the [top two layers][top], one output class is covered by signed wire events implying that output. Each event is an intersection of lower wire conditions. After switching, each such condition is exactly a width-$k$ CNF by excluding the rejecting paths of a depth-$k$ decision tree. Hence each covering event has mass at most $1/(2B)$.
* A nonempty literal or constant event has mass at least $1/2$, so none can contribute. At most one sign per gate can imply this output, since the other output occurs. With $S$ gates we get $(1-1/(2B))/2\le S/(2B)$, hence $S\ge B$ by integrality. This contradicts the assumption.

Thus for the **paper’s** groups, eventually the gate count is at least $2^{s+3}$, which suffices for the claimed strict bound. The [generic upper bound][upper] applies with $w=L=r$, since $m/r+1=O(r^{D-2}/\log r)$ and $2r+2\le 2^r$ eventually. This supplies the matching exponential order. Computing $s$ uses integer comparisons $r^\ell\ge2^{50k}$ and a search bounded by $m$.

## Other introduction claims and limits

For Theorem 1.1 the [paper][pad] and [Lean][group] do use the same group count. The [sparse slots][slots] are injective and eventually fit. The resulting placement only permutes the $n$ variables, including unused ones. The [conversion between sign conventions][signs] costs at most a factor of two on the upper side. Theorem 1.3’s [coefficient identity][triple] reverses the coefficients of the third factor so the index really is $i+l$. The [statements][claims] use the intended eventual quantifiers.

[CoverCount.lean](CoverCount.lean) verifies the finite signed-cover count given the balance, coverage, soundness, opposite output and mass hypotheses. Its [log](CoverCount.log) lists the dependencies. The application to the upstream lemmas, asymptotics and input disagreement proof are mathematical arguments here. We did not rebuild the upstream project or formalize those arguments end to end.

```sh
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false CoverCount.lean | diff -u CoverCount.log -
python3 -B witnesses.py | diff -u witnesses.log -
```

[diff]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/README.md#L33-L41
[intro]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/intro.tex#L17-L34
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Main.lean#L31-L50
[r]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/GreaterDepth.lean#L80-L89
[depth]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/depth.tex#L7-L25
[def]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Definitions.lean#L59-L76
[lower]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/GreaterDepth.lean#L28-L44
[wide]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Parities.lean#L177-L181
[fix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Circuits.lean#L121-L124
[survive]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/GreaterDepth.lean#L19-L26
[res]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Cover.lean#L192-L215
[corr]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Parities.lean#L39-L42
[top]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Cover.lean#L27-L58
[upper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/SizeOfForm.lean#L55-L62
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/tex/mainproof.tex#L62-L64
[group]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/SizeOfForm.lean#L101-L101
[slots]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Explicit.lean#L21-L49
[signs]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Sanity.lean#L25-L72
[triple]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Sanity.lean#L202-L205
[claims]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000150-depth-three-lower-bound/lean/DepthThree/Statements.lean#L15-L35
[switch]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Boolean/Switching.lean#L154-L168
