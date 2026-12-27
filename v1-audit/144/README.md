# Note 144 · Which circuits can attain the bound?

**Theorem 1.2 survives.** Its conclusion is that a directional affine disperser for dimension $k\le n$ requires at least $\lceil3n/2\rceil-k$ binary AND gates. The apparent omission of a direction condition in [the Lean lemma][statement] loses no dimension. The strict inequality in the lemma is necessary. A stronger consequence at equality gives a separate way to check the argument.

## Does the derivative point along the flat?

[The paper][paper] and [the formal definition][definitions] require every nonzero derivative to take both values on every nonempty affine flat of dimension $k$. In characteristic two subtraction is addition. The [comparison with prior work][prior] mentions checking only directions along the flat. Lean's `TwoInputs` does not require its witness direction to lie in the flat.

Suppose $D_d f(x)=f(x)+f(x+d)$ is constant on $F=x_0+U$. It is constant with the same value on $F+d$ because $d+d=0$. Over the two-element field the union is exactly $x_0+(U+\langle d\rangle)$. For $1\le k\le\dim F$ take a $k$-dimensional subspace of the enlarged direction space containing $d$, then translate it by $x_0$. Thus the two tests agree for positive $k$. At $k=0$ the along-flat test is vacuous. The actual test fails for every function when $n>0$. At $n=k=0$ the claimed lower bound is zero.

## Where the strict inequality enters

The [gate model][model] charges binary AND, with affine operations free. The shared [modular gate][mod] outputs one on odd parity at modulus two. Lean [attains the minimum][min], [spans the available wires][wires] and [can pad a short circuit][pad]. For $A$ products, reserve the last $t$ and put $a=\max(A-t,0)$.

* When $2t<n$, two distinct points $x,x+d$ agree on all $2t$ incoming values of the reserved gates. This is the only step needing that inequality.
* Keep both points while making the first $a$ products affine. For each pair of currently affine inputs $u,v$, one of $u,v,u+v$ has equal values at those points. Fix that form at its current value. This costs at most one dimension. When the sum is fixed, the product is either $u$ or zero. The [formal restriction][early] retains both points.
* All early wire derivatives are now constant. A reserved gate's two input derivatives vanish at $x$ and hence on the entire flat once they are constant there. Its product is unchanged by the translation. [Inducting over these gates][late] makes the output derivative constant, as in the [paper proof][pair].
* For $n>0$ take $t=\lfloor(n-1)/2\rfloor$. The resulting dimension $r$ satisfies $n-a\le r<k\le n$. Hence $A>t$ and $A+k\ge n+t+1=\lceil3n/2\rceil$. This also checks [the natural subtraction and rounding][finish] when the original circuit could have been short.

## A necessary condition at equality

For a disperser with $n>0$ and $A=\lceil3n/2\rceil-k$, reserve **one more gate**, giving $t=\lceil n/2\rceil$ and $a=n-k$. Now any collision in the $2t$ incoming values would produce a forbidden flat of dimension at least $k$. Thus for every legal ordering of a circuit at equality, these values determine the input. In even dimension the map is bijective. On uniform input, the last $n/2$ products are consequently independent bits, each one with probability $1/4$.

For $n=2m>0$ the sum of $m$ disjoint pair products has nonconstant derivative in every nonzero direction. It uses $m$ products. This attains the bound at $k=n$ and rules out replacing $2t<n$ by $2t\le n$ in Lemma 2.2 (take $a=0,t=m$). In odd dimension $n\ge3$ use one triple product and pair the remaining variables. Any nonzero shift on the triple changes its indicator at exactly two of eight points. A nonconstant derivative on one block cannot cancel against functions on disjoint blocks. This attains the odd ceiling. For $n=1$ all derivatives are constant.

## Exact test for even dimension at the full dimension endpoint

Here is a further independent check for $n=2m$, $k=n$, using exactly $m$ products. Express each incoming wire as an affine form in the original input plus an XOR of earlier products. Draw a directed edge from each product to every later gate or final output where its coefficient occurs after cancellation. Then the function passes the test **if and only if** the $2m$ linear parts form a basis and each gate has a path to the output.

A common nonzero kernel direction would leave every product fixed, giving a constant output derivative. With a basis, use the affine forms including constants as coordinates, so gate $i$ is

$$
g_i=(x_i+U_i)(y_i+V_i)
$$

where $U_i,V_i$ use only earlier products. A missing path would let one shift $x_i$ without changing the nonlinear part of the output.

Conversely assume a constant output derivative and process the gates in reverse order. For gate $i$ take a relation containing it, either the output with its affine term removed or one incoming XOR of an already processed successor. The derivative of this relation is constant, and the later gate derivatives in it are zero by induction. Fix earlier coordinates and vary $x_i,y_i$. Only $D_d g_i$ can now vary. Its two linear coefficients are the changes of the opposite factors, so both changes vanish. Consequently $D_d g_i=0$ and $D_d U_i,D_d V_i$ are constant, equal to the shifts of $x_i,y_i$. This supplies the relations for the next reverse step. Since every product derivative vanishes, both incoming XOR derivatives vanish too, forcing all coordinate shifts to be zero.

For gate $i$ there are $2(m-i)+1$ later coefficient slots including the output. Choosing a nonempty subset for each gate gives $\prod_{j=0}^{m-1}(2^{2j+1}-1)$ normalized descriptions, counting circuits with possible repetitions of functions. The analogous full-rank and path conditions alone fail for odd $n$. Both products in $ab+ac$ reach the output and their four inputs span all three coordinates, yet shifting both $b,c$ preserves the output.

## Replay and limits

[The finite checker](gates.py) compares both direction tests for every Boolean truth table through four variables. It also checks all normalized descriptions through eight variables, finding 27,559 successes out of 65,536 at eight, and tests both constructions through twelve variables. Run `python3 -B gates.py` and compare [the output](gates.log). [The Lean file](Boundary.lean) checks the translation identity, two Boolean steps and both rounding arguments with Lean 4.34.1 and Std. Run `lean -j1 -DautoImplicit=false Boundary.lean` and compare [the axiom reports](boundary.log).

The dimension argument and the general classification are written proofs. This pass did not rebuild the upstream project or check the other explicit constructions. Equality at $k=n$ gives no construction for small $k$.

[statement]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Statements.lean#L16-L25
[definitions]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Definitions.lean#L28-L65
[min]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Circuits.lean#L180-L203
[wires]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Circuits/Wires.lean#L17-L61
[pad]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/Circuits/Wires.lean#L57-L61
[early]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/TwoInputs.lean#L33-L61
[late]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/TwoInputs.lean#L78-L112
[finish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/lean/AndGates/TwoInputs.lean#L114-L148
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/intro.tex#L3-L16
[prior]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/intro.tex#L25
[model]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/pair.tex#L3-L9
[pair]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000144-multiplicative-complexity-lower-bound/tex/pair.tex#L39-L53
[mod]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean#L91-L98
