# Note 216 · Does the printed certificate work without Lean’s special rule for pins?

**Yes. A separate implementation of all 240 transitions reproduces all four lower bounds in the paper.** It uses the [printed test][certificate], including the input factors at pinned vertices. Its starting table puts the available mass at message −5. The [empty Lean starting table](../../findings-56-58/Transport58.md) still fails the printed test when paired with either real first output. Finding 58 concerns which pairs of tables qualify. The numerical conclusion survives.

| Choice of $\eta$ | One positive end | Both ends positive |
| --- | ---: | ---: |
| $+1$ | 0.5000012 | 0.4599423 |
| $-1$ | 0.4999982 | 0.4599393 |

Each entry is rounded **down** to seven places. These are lower bounds for the ideal coloring in [equation (7.11)][numbers]. The earlier [repair of Lean’s tables](Rounds.md) preserves the slightly smaller [formal bounds][formal]. It did not establish these digits.

## How we checked the numerical inputs

[The Python check](verify_tables.py) generates its own integer tables. Every one of the 385 density entries, 16,149 noise entries and 9,224 label entries agrees with [the original generator][tables]. It also checks the outgoing message and all 10,648 decisions about the final color against [the code][rule] using the [paper’s median test][median]. It verifies reversal of the integer decisions, including ties.

* For $\pi$ we use $\pi/4=\arctan(1/2)+\arctan(1/3)$ with two consecutive alternating sums. For square roots, integer square roots give an enclosure of width $2^{-192}$.
* For $e^{-t}$ round $t/64$ up. Evaluate the degree-45 Taylor polynomial for the negative exponential, subtracting upper bounds on odd terms and adding lower bounds on even terms. Taylor’s remainder is nonnegative. Square this nonnegative lower bound six times, rounding down. For the noise kernel take the larger distance to the two ends of the interval for $\beta$.
* For a standard normal probability between zero and $x\in[0,8]$, integrate the degree-201 and degree-200 Taylor bounds for $e^{-u}$ after substituting $u=t^2/2$. Use symmetry on the negative side and monotonicity beyond eight. An interval mass uses a lower bound at the right endpoint minus an upper bound at the left, or zero if larger.
* For [the grid discount][poisson] put $r=2/\tau^2-1+1/\sigma^2$. A lower bound for $2\pi^2/(r\delta^2)$ and the first 81 terms of the positive exponential series bound its negative exponential $\theta$ from above. The resulting $\kappa(1+2\theta/(1-\theta))$ is at most one.

## A second calculation of the tails

Use centered integer coordinates, with $\delta=1/32$. Let $D_x$ be the integer lower approximation to $2^{35}\delta\phi_1(\delta x)$. For every second argument, the total mass over messages at $x$ is exactly $D_x$ in this scale. Outside the stored strip $|x+z|\le82$, put it all at −5. Outside $|x|\le192$ take zero.

For two inner grid indices $i,j$ let $h=i+j$ and $s=h+y$. The two factors of $J_k$ read slices with the **same** sum of indices, since $i+(j+y)=j+(i+y)=s$. The [new implementation](independent.cpp) groups by $s$ and convolves the two message columns at each fixed $h$. Exchanging the two columns preserves both the sum and the decision, so unequal pairs count twice. It uses 14 classes describing the outgoing message and the accepted replies in **every** round. The [original program][types] groups by the 11 outgoing messages before the last round.

At a pin both decisions ignore the incoming messages. Summing over the two incoming columns gives exactly $D_iD_j$, even outside the strip. This is where completing the input matters. We apply the label weight first to the convolution of the totals, then the noise weight. The [original pin calculation][pin] rounds these products in the opposite order.

For ordinary labels we omit terms outside the strip. Both sums use nonnegative weights. In units of $\delta p$ and $\delta J$, the inner noise weight is $\kappa^2\delta\phi_\tau$ and the printed outer one is $\kappa\delta\phi_\tau$. Using the former for both only decreases the allowance. On each update we cap every rounded tail above −5 by $D_x$. These tails are nested. Their successive differences give nonnegative entries, with the remainder at −5. The required inequalities apply to **tails**. A difference of two rounded tails need not be a lower bound on a single message probability.

After transition 240 the last calculation pairs the views at $(x,y)$ and $(y,x)$. Test the reply from each end using the other end’s outgoing message. We accumulate the two events directly, applying the last shift after summing over accepted classes. The [paper’s code][final] shifts each class pair separately. Both calculations use the final factor $\kappa^2$.

## Can a sum exceed its integer range?

One possible failure would be a corrupted tail or subtraction from a smaller total. The following bounds hold for **every** allocation with the given totals. They cover the [original integer types][widths] and the separate computation.

Let $C_h=\sum_{i+j=h}D_iD_j$. For each $h,y$, the four label weights sum to at most one. The total contribution from all classes before the inner noise weight is at most $C_h$. With $W_h(x)$ denoting the integer noise coefficient at scale $2^{63}$, set

$$
E_x=\left\lfloor 2^{-63}\sum_h C_h W_h(x)\right\rfloor.
$$

For fixed $x,y$ the sum over all view classes is at most $E_x$. For each outer argument the noise weights also sum to at most one, so every cumulative update at $x$ is bounded by the same number. The check gives

| Quantity | Upper bound | Required range |
| --- | ---: | ---: |
| Twice a density digit | 856,722,022 | below $2^{32}$ |
| $C_h$ | 10,407,460,825,199,061,891 | below $2^{64}$ |
| $E_x$ | 14,718,372,189,853,945,714 | below $2^{64}$ |
| All joint terms after the 64-bit shift | 75,557,860,614,067,793,975,156 | below $2^{128}$ |

The last estimate is $\lfloor(\sum_x E_x)^2/2^{64}\rfloor$. Even the sum fits in 64 bits after the remaining 14-bit shift. Products of two 64-bit values use 128 bits before shifting. The tail cap and nesting justify the [subtractions][tail].

## What reaches Theorem 1.1

Sign reversal turns the second row of the table into bounds for the opposite color of the first rule. The ideal cut probability is at most $1-0.4599423-0.4599393=0.0801184$. The marginal lies between $0.5000012$ and $1-0.4999982$, giving bias at most $0.0000018$. With [the earlier truncation estimate](README.md), allow $2^{-160}$ per event. Both bounds then meet [Proposition 7.1][prop]. The [transfer to bisections][prop] gives less than $0.1202N$ cut edges for the stated orders. The [formal proof][route] uses its own numerical certificate and [the same transfer][main].

## Reproduction and limits

Use Python 3.10 or newer and a C++17 compiler with unsigned 128-bit integers. Set SOURCE to the pinned checkout. From this directory run

~~~sh
out=$(mktemp -d)
clang++ -std=c++17 -O3 -Wall -Wextra -Werror independent.cpp -o "$out/rounds"
python3 -B verify_tables.py "$SOURCE" "$out/rounds" > "$out/result.log"
diff -u independent.log "$out/result.log"
~~~

[The transcript](independent.log) includes the integer totals at scale $2^{62}$ before multiplying by $\kappa^2$. To compute without importing any upstream code, replace the source argument with a single dash. We repeated this calculation in isolated Python mode with no source argument other than the dash. It matched every output line except the omitted confirmation of agreement with the upstream code. Omitting the executable checks just the inputs and integer bounds.

We also reran [the original calculation](../../findings-56-58/run-paper.sh) and matched [its output](../../findings-56-58/paper.log) byte for byte. The second program implements Section 7 only. Its correspondence with the finite sums and the bounds on intermediate values are written arguments with executable checks. We did not verify the C++ compiler, reprove the integral identities, rebuild the Lean project or independently implement the appendix calculations.

[certificate]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L104-L119
[numbers]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L136-L153
[formal]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Run/Numbers.lean#L13-L27
[tables]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/code/check.py#L34-L113
[rule]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/code/rule.py#L6-L19
[median]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L26-L40
[poisson]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L81-L102
[types]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/code/check.py#L125-L147
[pin]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/code/sums.c#L36-L51
[final]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/code/sums.c#L164-L177
[widths]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/code/tables.h#L11-L37
[tail]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/code/sums.c#L102-L121
[prop]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/tex/rule.tex#L4-L11
[route]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Rule.lean#L44-L57
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000216-cubic-bisection-tree-bound/lean/Bisection/Main.lean#L16-L27
