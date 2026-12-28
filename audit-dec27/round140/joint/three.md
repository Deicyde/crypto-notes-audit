## Three labels suffice for the same tradeoff

The [selector proof](README.md#exact-cost-at-every-round-limit) uses a different output for every pointer leaf. The same price at **every** round limit is possible with just three labels. This also tests the two-witness condition on a leaf, since now several selector values can have the same output.

Keep the grid and the selector. Write $s=1[y=0]$, let $f$ indicate that every row has a one, and let $z$ count empty rows. Below the root add the stop value 0 to each pointer alphabet. Write $P=1$ when the pointer runs all $h$ steps without a stop, counting $y=0$ as stopping at the first step. Report the following functions at the ordered labels $0<1<2$.

| Condition | $(a_0,a_1,a_2)$ | $(b_0,b_1,b_2)$ |
|---|---|---|
| $B\le A$ | $(sf,1-P,1)$ | $(1,z+1-s,P)$ |
| $A<B$ | $(P, f\lor(1-s),1)$ | $(1,1-P,sz)$ |

Here $f\lor(1-s)$ is the indicator of the union. The two possible values of $P$ are certified along a path. The indicator $P$ is a sum of complete path indicators, each reading $h$ coordinates, as in [Stop.lean](../Stop.lean). The other certificates and degrees are as in the larger family. In the first row, $sf$ rules out both an empty row and a positive selector, and $1-P$ excludes $P$. In the second, $P$ rules out both $1-P$ and a zero selector, and $f\lor(1-s)$ excludes $sz$. This verifies all ordered pairs.

For $y=0$ the answer is label 0 or 1 according to grid success or failure in the first row of the table, and 1 or 2 respectively in the second. For $y>0$ the answer on stopping is 1. On survival it is 2 in the first row and 0 in the second. Each point has exactly one active label. On a constant-answer leaf, its two functions are both everywhere nonzero, so all earlier left functions and later right functions vanish throughout.

**The same formula for $Q_r$ holds.** The old upper strategy works unchanged, with the option of ending on a stop. Every coordinate is sensitive on some input, proving the one-round claim. For multiple rounds we need care because label 1 can occur on both sides of the selector.

Analyze a tree that reads the selector in batch one and remembers it, omitting later reads of it. This transformation can add a query on a path where the original never asked for the selector. We use only the following two kinds of paths. On both kinds the original is forced to read it.

* For $y=0$, force the grid to use every cell and finish with label 0 or 2, whichever is the grid's extreme label. When the desired grid answer is yes, use the [grid adversary](../grid/Grid.md). To force no, keep each incomplete row at zero. Give completed rows a one on the completing batch until the last such batch, where one of the last completed rows gets only zeros. Before this last batch both outcomes remain possible. Changing the selector to a positive value now changes the output for either result of the pointer.
* For $y>0$, answer with branch choices only, using the [least populated child rule](../Batch.lean). The path survives. Changing the selector to zero changes the output, and replacing any unqueried on-path digit by a stop changes it too. Thus all path digits must be read. This is exactly the sensitivity used by [Two.lean](../Two.lean).

On these paths the new tree never costs more than the original. Its first batch is fixed, including the selector. The two lower bounds on that batch and the remaining work apply verbatim, proving the same minimum. In particular when $m=AB-h+2$ this gives unrestricted cost $AB-h+1$ and forces $h$ rounds at budget $AB$.

This extension is a written proof. [three.py](three.py) evaluates all inputs on four small products, checks certificates, degrees and ordering, then recomputes the one- and two-round optima over all first batches using [check.py](check.py). The [four results](three.log) include all 139,968 inputs and 8,192 first batches for $A=B=3$, $m=2$.
