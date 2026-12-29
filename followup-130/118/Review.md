# Note 118 · Which measure of share length survives a change of secret?

**Theorem 1.1 survives.** The proof passes from a uniform bit to any nonconstant secret for the bound on share size. The same passage would be invalid for the entropy of a share.

[Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000118-secret-sharing-superlinear-shares/tex/intro.tex#L9-L17) bounds average length. [Theorem 10.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000118-secret-sharing-superlinear-shares/tex/superlinear.tex#L4-L12) gives a total entropy bound for one bit. [Remark 11.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000118-secret-sharing-superlinear-shares/tex/limits.tex#L18-L20) extends the length conclusion to longer secrets. Lean distinguishes [entropy, log of support size and the two requirements on the secret](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000118-secret-sharing-superlinear-shares/lean/SuperlinearShares/Definitions.lean#L61-L84). The [two versions of the lower bound](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000118-secret-sharing-superlinear-shares/lean/SuperlinearShares/Statements.lean#L19-L47) use those different quantities.

Consider one party who receives the secret itself. Only the empty set is unauthorized. For a secret that equals one with probability $1/4$, the share has entropy about 0.8113 bits. Making the same two values equally likely raises its entropy to one bit. Its support still has size two. This example tests the change of distribution in isolation. It says nothing about the asymptotic bound for the paper’s chosen families.

The [proof for arbitrary secrets](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000118-secret-sharing-superlinear-shares/lean/SuperlinearShares/Basic/Schemes.lean#L178-L212) selects two possible secrets and assigns them equal weight, keeping the original conditional share distributions. Each new share value therefore occurs in the original support. For each party the required inequalities are

$$
H(X'_v) \le \log_2 |\operatorname{supp} X'_v| \le \log_2 |\operatorname{supp} X_v|.
$$

This is exactly the order used in `NeedsInTotal.le_totalSize`. The [final proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000118-secret-sharing-superlinear-shares/lean/SuperlinearShares/Main.lean#L20-L37) sets the error margin to one and divides by the positive number of parties. Both the ordinary and explicit families use this argument. The large-size threshold for the separate error theorem may depend on the margin, as the paper states.

Run `python3 check.py` in this directory to compare the [numerical illustration](check.py) with its [output](check.log). The general argument above is a source review and a written proof. No Lean rebuild was performed.
