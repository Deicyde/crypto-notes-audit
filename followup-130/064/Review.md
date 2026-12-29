# Note 64 · Reusing the same decision for several votes

**The paper and Lean group the preliminary tests differently. The bound on disagreement survives either grouping.** In [Part III][paper], Alice decides once whether to keep a network and uses it for several [key bits][key]. The [source comments][change] say that the formal version tests afresh for each bit.

Suppose the preliminary test passes with probability $p$ and a fresh vote disagrees with probability $d$. With a shared test and two independent votes, the probability of any disagreement is $p(2d-d^2)$. With two separate tests it is $2pd-p^2d^2$. The difference is $p(1-p)d^2$. For example, if $p=d=1/2$ the two probabilities are $3/8$ and $7/16$. This example illustrates the event calculation without specifying a network.

For one vote [Lean factors the error][test] as $pd$ because the preliminary trial is independent of the vote. If the expected margin is at least $\theta$, a wrong vote requires margin at most zero and the [lower tail][vote] applies. Otherwise passing the test requires margin at least $2\theta$ and the upper tail applies. A tie contributes to the lower-tail event, so the sign convention at zero cannot increase the bound.

The [network estimate][bound] and [uniform estimate][all] control this single-bit error. For $j$ bits the probability of any disagreement is at most $jpd$ under either schedule, by the union bound. Agreement on every bit ensures agreement on their product. This checks the effect of test reuse on honest agreement alone.

Run `python3 -B check.py` here for the [independent check](check.py) and compare the [output](check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000064-key-agreement-from-planted-clique/tex/tensor-pca.tex#L278-L286
[key]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000064-key-agreement-from-planted-clique/tex/tensor-pca.tex#L89-L91
[change]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000064-key-agreement-from-planted-clique/lean/PlantedClique/TensorPca/Key/Bit.lean#L13-L16
[test]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000064-key-agreement-from-planted-clique/lean/PlantedClique/TensorPca/Key/Bit.lean#L108-L128
[vote]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000064-key-agreement-from-planted-clique/lean/PlantedClique/TensorPca/Key/Bit.lean#L81-L93
[bound]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000064-key-agreement-from-planted-clique/lean/PlantedClique/TensorPca/Key/OneNetwork.lean#L23-L37
[all]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000064-key-agreement-from-planted-clique/lean/PlantedClique/TensorPca/Key.lean#L25-L33
