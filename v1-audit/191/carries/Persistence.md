# Why a negative carry needs its own case

**No constant can replace the second case by making the first bound looser.** In a single graph allowed by Theorem 1.3, arbitrarily long prefixes of paths to the finish pass the modular tests while the carry stays negative and the block lengths grow without bound. Both [the paper][paper] and [Lean][lean] keep the necessary case. The paths fail the final translation test, as required.

## A fixed machine and one input

Modify any [machine from Section 4][machine]. On a positive input, decrement counter one, restore it and enter the old machine. On input zero, take the zero branch on counter one, increment it twice, then test counter two once before entering a loop testing counter two. Each zero branch in the loop returns to the loop. A successful decrement of counter two at either test goes to halt. The latter branches are unreachable in a true run. The new machine still has an undecidable halting set, differing at most at zero, and every halting run ends with empty counters.

Use input zero, so the initial packed value is $N=1$. The [graph][graph] checks the condition on $a_j$ modulo six. It leaves the [equations relating the guessed lengths][equations] to the translation test. In particular a passive operation with nonzero incoming carry could **never** occur if we imposed $b_j=\rho_j a_j$ in advance, since passivity gives $y_{j-1}=6(\rho_j a_j-b_j)$.

## Following the carries from the left

Start with $z_0=w_0=0$ and $b_0=1$. Use $6a_j+u_j=6b_{j-1}+w_{j-1}-400z_{j-1}$ and the two [carry equations][equations] to compute $u_j,w_j,z_j$ in order. These are candidate carries before testing the final boundary.

1. Take the four correct guesses $(1,1),(1,2),(2,4),(4,4)$ for the initial zero test, two increments and the first test of counter two. All carries vanish.
2. On the first trip through the loop take $(a_5,b_5)=(4,1)$. The guard passes. The result is $u_5=0$, $w_5=-18$ and $z_5=-7182=-6D$ for $D=1197$.
3. Take any positive number of further zero branches, starting at $a_6=400D-2=478798$. Use $b_j=a_j+(-1)^{j-1}D$ and $a_{j+1}=b_j+400D$ while continuing the loop. Since $3\mid D$, both guesses are 1 modulo three. Substitution gives $u_j=w_j=0$ and $z_j=-6D$ throughout. The ratio $6b_j/|z_j|=b_j/D$ starts at $399-2/D$ and increases by 399 or 401 at each step. Only the second persistence case applies.
4. Exit via a decrement of counter two with guesses $(3,1)$. This passes the guard, has the required ratio and ends with $b_\ell=1$. Nevertheless $u_\ell=6b_{\ell-1}+400\cdot6D-18$, $w_\ell=y_{\ell-1}-1200u_\ell$ and $y_\ell=480001u_\ell-400y_{\ell-1}\ne0$. The endpoint fails.

## Why the proof still works

[Step 2][active] uses $400-18=382\ge200$. In its split at $s=14t$, the coefficient left on $t$ is at least $1-98/200>1/2$. In the other branch $s-7t>s/2$. This gives the printed $7\cdot28=196$ bound. A persistent carry leaves a jump of at least $(400-196)|z|=204|z|$ with opposite sign. In the second case this follows directly from $w=0$, $z<0$ and $b>0$. Lean needs only those facts about the previous operation, so its weaker premise is sound. The strict gap $204>196$ forces growth at an active successor. A passive successor preserves negativity. Neither can reach a zero final carry.

[Exact replay](jumps.py) checks guards, carries and the [original affine matrices][factors] for seven lengths through 127 extra zero branches. The [log](jumps.log) records rejection in every case. The unbounded family follows by the recurrence above. This test concerns a permitted fixed machine, without assuming any particular control states in the existentially chosen upstream machine.

[machine]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/machines.tex#L3-L29
[graph]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Graph.lean#L39-L57
[equations]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L64-L89
[paper]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L101-L112
[active]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L91-L99
[lean]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/SL3/Carries.lean#L134-L161
[factors]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/tex/sl3.tex#L11-L19
