# Note 78 · The vote bound with finite random coins

**The $e^{-\tau/18}$ term is the majority estimate for ideal votes. The formal argument explicitly budgets for finite sampling as well.** The [paper][paper] first passes to uniform choices, charging the resulting change in distribution, before bounding disagreement. These are two separate steps.

The [one-vote identity][one] gives probability $2/3$ for a correct ideal vote at any fixed bit. For $\tau$ independent votes the margin over one half is $1/6$, so Hoeffding gives $e^{-2\tau(1/6)^2}=e^{-\tau/18}$. A tie counts against the estimate. The [formal tally bound][tally] applies a union bound over positions. The [finite sampler][coins] contributes at most $2^{-\tau}$ per vote, giving the [combined bound][both]

$$
|J|\big(\tau 2^{-\tau}+e^{-\tau/18}\big)
$$

for a set $J$ of positions. At $\tau=2$ an ideal position gets exactly one correct vote with probability $4/9$. Charging every tie gives the upper estimate $5/9$. The exponential estimate is looser and the combined bound can exceed one at this small size.

For $\tau\ge4$, the extra term is at most the majority allowance. Indeed $\tau\le2^{\tau/2}$ from four onward, and $(\ln 2)/2>1/18$. Thus even with finite coins the estimate is at most $2|J|e^{-\tau/18}$. The check uses exact integer binomial counts and the rational upper bound $e^{1/18}\le18/17$ to verify the ideal tail through 256 votes.

Run `python3 -B check.py` here for the [independent check](check.py) and compare the [output](check.log). This review covers honest correctness only. We read the source without rebuilding the upstream project.

[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000078-key-agreement-against-log-depth/tex/protocol.tex#L67-L68
[one]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000078-key-agreement-against-log-depth/lean/LogDepthKeys/Protocol/Exchange.lean#L178-L183
[tally]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000078-key-agreement-against-log-depth/lean/LogDepthKeys/Protocol/Votes.lean#L43-L53
[coins]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000078-key-agreement-against-log-depth/lean/LogDepthKeys/Protocol/Coins.lean#L82
[both]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000078-key-agreement-against-log-depth/lean/LogDepthKeys/Protocol/Votes.lean#L55-L68
