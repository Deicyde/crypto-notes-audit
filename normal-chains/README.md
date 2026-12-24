# Finding 55 · Normal covers and two free generators

**There is a regular cover of the same size with the same solution count as the irregular example.** It has 4,096 sheets and 577 independent solutions. The agreement persists on intersection with every level of the original congruence chain. Taking the normal core of the irregular cover instead produces $2^{2059}$ sheets and strictly lowers the dimension per sheet. These are two different ways of addressing the formal normality requirement.

[Normal.md](Normal.md) proves the count and gives a family of limits for chains normal in the original free group. If the original large limit is $L$, this family includes $L-1+1/r$ for all positive integers $r$ and also $L-1$. These already supply infinitely many values strictly between $L/2$ and $L$. Powers of the characteristic suffice for the varying finite parameter. The full set of limits for normal chains remains open.

## How large must the ambient free group be?

[Two.md](Two.md) gives a fixed substitution that transfers any prescribed residual chain on a free group of finite rank to a chain on two generators. It preserves every normalized nullity along the chain and preserves the prime-power restriction when imposed. In particular the rank of the free group in Note 195 can be reduced from 3,969 in the binary example to **two**, the smallest possible rank. This changes the group words in the entries. It leaves the dimensions of the matrix unchanged.

[Checks.md](Checks.md) explains why a simpler substitution fails and verifies concrete noncommuting examples. The statements here strengthen the original result. They do not invalidate the main theorem or establish convergence along arbitrary normal chains.

## Reproduction

Run **bash check.sh** with Python 3.10 or later. It verifies the package checksums and compares two standard-library replays with [normal.log](normal.log) and [transfer.log](transfer.log). The scripts check finite action and interpolation formulas, explicit group images and matrix ranks. The general transfer, limits and minimality are written arguments. No new Lean verification is claimed.
