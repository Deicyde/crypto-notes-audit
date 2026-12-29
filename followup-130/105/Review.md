# Note 105 · Reversing six updates in two different groups

**Partial review of the functional identity.** The [paper’s recurrence](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000105-six-round-luby-rackoff-bound/tex/intro.tex#L13-L14) alternates two groups and multiplies on the right. The [six-step implementation and proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000105-six-round-luby-rackoff-bound/lean/LubyRackoffSix/ByCounting.lean#L17-L33) use exactly that order.

Each new value lies in the same group as the value two indices earlier. In the reverse direction the equality

$$
(x_{d-1} f_d(x_d)) f_d(x_d)^{-1}=x_{d-1}
$$

uses associativity and right cancellation. It does not require the two factors to commute. Starting with $(x_6,x_7)$, the formal definition recovers $x_5$ first, then $x_4$ down to $x_0$. The two groups regain their original positions after six updates. The same identities in the opposite order also give encryption after decryption.

For a check that exercises the order of multiplication, we used the six permutations of three objects for the first group and addition modulo two for the second. We varied all 36 maps from the second group to the first and used the three coordinate parities in the other direction. All 432 combinations of map and input returned the starting pair.

Run `python3 check.py` here for the [finite check](check.py) and [log](check.log). The test uses a subset of the allowed functions. The written identity is general. No Lean rebuild or security assessment was performed.
