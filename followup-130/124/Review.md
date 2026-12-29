# Note 124 · Converting the honest coin error to an expectation

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000124-ot-or-bob-estimates-alice/tex/coins.tex#L9) permits a negligible deviation of the parties’ honest outputs from a shared fair bit. The [formal estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000124-ot-or-bob-estimates-alice/lean/OTThreshold/CoinTossing/Views.lean#L89-L102) needs both a small signed mean and a small expected difference. The quantity called [differ](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000124-ot-or-bob-estimates-alice/lean/OTThreshold/CoinTossing/Views.lean#L47) takes values 0 and 2, so its expectation is **twice** the disagreement probability.

To check the constant, put mass $1/2$ on 00, $1/2-δ$ on 11 and $δ$ on 01, for $0≤δ≤1/2$. Its total variation distance from the ideal pair is $δ$. Alice’s sign has absolute mean $2δ$ and the expected difference is also $2δ$. Both factors of two can be attained at once.

Both functions have range of width two. Transferring probability mass of at most $δ$ from one pair to another therefore changes either expectation by at most $2δ$. The proof first requires distance at most $η/2$, which yields exactly the requested $η$. This explains the half in the formal use of eventual correctness. The written check concerns only the two honest-output estimates, with no claim about other parts of the theorem.

An [exact count](check.py) over all 6,545 laws in increments of 1/32 confirms the inequalities. Both are tight at once at positive distance for 32 of these laws. Run `python3 -B check.py` here and compare the [output](check.log).
