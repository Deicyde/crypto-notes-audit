# Note 57 · What bit-recovery guarantee does the encryption corollary supply?

The [paper](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000057-one-hard-code-suffices/tex/intro.tex#L23-L23) refers to Alekhnovich’s method. The [registered corollary](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000057-one-hard-code-suffices/lean/OneHardCode/Statements.lean#L36-L38) and its [proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000057-one-hard-code-suffices/lean/OneHardCode/Main.lean#L84-L85) invoke the shared [one-bit family](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Cryptography/Definitions/Encryption.lean#L83-L87). The [published statement map](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000057-one-hard-code-suffices/lean/README.md#L13-L13) identifies this particular conclusion. The question here is which honest decryption errors it controls.

[Correct](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Cryptography/Definitions/Encryption.lean#L24-L32) bounds the average error for each bit fixed before key generation. Suppose a bit is instead chosen as a function of the key pair, with encryption coins drawn afterward. Writing $e_b(K)$ for the error on bit $b$ with key pair $K$, the worst such choice has error

$$
\mathbb E_K\max(e_0(K),e_1(K))≤\mathbb E_K e_0(K)+\mathbb E_K e_1(K)≤2δ.
$$

This factor is sharp for abstract error tables. With two equiprobable keys and rows $(1/4,0)$ and $(0,1/4)$ the two fixed-bit means are $1/8$, yet the mean maximum is $1/4$.

**The family still gives negligible honest recovery error with this choice.** [Polynomially](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Cryptography/Definitions/Levels.lean#L25-L28) lets us request the fixed-bit estimate $n^{-(j+1)}$ and use $2n^{-(j+1)}≤n^{-j}$ for $n≥2$. The [single-trial estimate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Cryptography/Noise/Encryption.lean#L48-L49) is a separate intermediate guarantee. This review is limited to the correctness clause of the encryption corollary.

[Finite check](check.py) · [Output](check.log)
