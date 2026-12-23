# Note 153 — what the negative graph reveals

**Verdict.** The [informal description](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/idea.tex#L221-L226) needs a qualification if “neither input shows which block is active” is read as a guarantee at each node. The negative graph can identify the active block even when half the blocks are marked. A small monotone circuit can certify that identification. A different circuit with just $v+1$ gates shows why the proof needs an exceptional set of random choices, even after the allowed deletions. I found no failure of the exponential matching theorem. The [abstract](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/intro.tex#L1-L3) already acknowledges leakage in general.

All references are to upstream commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`. The calculations below use the paper's construction before degree reduction.

## An observable location

Use the [paper's parameters and choices](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L93-L125), with $d=8^8$ and $v=2m-1$ ordinary nodes. Fix $b$, draw $\kappa,\rho$ as in the paper and take $x$ uniform on $\Sigma(b)$. The observer gets the labeled graph $\Gamma-\delta(U)$, without the parameters. Write $t=t_u=dJ'_u$ at an ordinary node $u$. Each block contains a complete bipartite graph on $t+t$ vertices. If $U$ meets the block, it marks one vertex of each sign. Each marked vertex then has degree 1 inside the block, each unmarked vertex has degree $t-1$, and an untouched block retains all degrees $t$. Since $t\ge3$, the graph determines all the marks. The isolated minus vertex inside the distinguished block at $h_0$ is visible too.

Call a block a candidate at $u$ if its marked minus vertex has color zero. At the pigeon paired by color zero with the closed hole, also require the index of that vertex to be 1, since $j_{h_0}=1$. The active block is a candidate because its minus mark is $q_u(0)=(0,j_{\mathrm{nb}(u,0)})$.

**These are exactly the possible active locations.** Choose one candidate per ordinary node. Color zero pairs the nodes bijectively, so each chosen minus mark sets exactly its partner's index. The mark at the closed hole fixes the remaining ordinary index. Map each index by its injection to the chosen block and put the $J_u-1$ other external positions into unmarked blocks. There are enough since the observation arose from a valid draw. Choose each mask $\lambda_u$ to send the chosen plus mark to $q_u(b_u)$. All remaining internal entries can be realized by the [allowed sets](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/dnf.tex#L93-L98).

In fact these choices are conditionally uniform on the product of the candidate sets. Every index assignment has the same prior mass. Each choice admits the same number of injections into the unmarked blocks and $(t_u-1)!$ masks at each node. After averaging the allowed sets, each internal empty entry has mass $1/2$ and each specific pair has mass $1/(2t_u^2)$. Their counts do not depend on the chosen candidates. The same argument shows that the graph's marginal law is independent of $b$.

If there is exactly one candidate, its location is certain. This can happen with $\lfloor L/2\rfloor$ marked blocks at **every ordinary** node. Mark the active block and use internal pairs whose minus colors are nonzero for all other marks. This is legal since $2J_u\le L$. For a monotone detector, test degree at least two at each eligible minus vertex by an OR of pairwise ANDs of its internal edge bits. For location $\ell$, AND these tests across all eligible vertices outside $\ell$. On encoded negative graphs this output fires exactly when $\ell$ is the unique candidate. All the detectors together use $O(v)$ gates for fixed gadget sizes, including the inputs.

## How often it happens

Set $N_u=L-J_u$. Let $r_u=1/d$ except at the closed hole's partner, where $r_u=1/(dJ_H)$. This is the fraction of eligible minus vertices. The candidate count is

$$
1+\operatorname{Binomial}(N_u,r_u/2).
$$

Only internal entries can add candidates. Their laws are independent, and conditioning on all injections and indices leaves the same count distribution. Counts therefore factor across nodes. With $p=r_u/2$, the optimal guessing probability at $u$ is $\mathbb E[1/(1+\operatorname{Binomial}(N_u,p))]=(1-(1-p)^{N_u+1})/(p(N_u+1))$, by the binomial theorem.

Over layouts, the probabilities that the location is forced for **every**, a **uniform**, or **some** $x\in\Sigma(b)$ are respectively

$$
(1-3r_u/4)^{N_u},\qquad (1-r_u/2)^{N_u},\qquad (1-r_u/4)^{N_u}.
$$

An eligible pair is available with probability $3r_u/4$, sampled with probability $r_u/2$, and compulsory with probability $r_u/4$. Thus even the first event occurs at a positive, extremely small limiting fraction of nodes in probability, by independence and fixed table lengths. Yet even the last event occurs at more than $k=\lfloor v/(40d)\rfloor$ nodes with probability at most

$$
2^v\exp[-L(k+1)/(8dJ_H)] < 2^{-15v}.
$$

Use a union bound over sets of $k+1$ nodes and $N_u\ge L/2$. The [paper's constants](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L93-L98) imply $L\ge64d^6J_P^2$, hence $L/(320d^2J_H)\ge d^4/5>16$. These detectors use only the minus marks. For each fixed layout and mask, their possible output patterns over $\Sigma(b)$ are identical for every $b$.

## Why the probability qualifier matters even after deletion

Take one fixed host edge within block 1 at every ordinary node, from plus $(0,1)$ to minus $(1,1)$. Let the sole noninput gate OR these $v$ edge bits. Fix $\rho$ with every index 1 and every mask the identity. Write $B$ for the negative tables on which this gate rejects, and $B^*=\{b:B\cap\Sigma(b)\ne\varnothing\}$ as in the [labeling proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L176-L197).

With probability $L^{-v}$ over $\kappa$, block 1 is active at every ordinary node. Now the minus endpoint of each tested edge is unmarked, and its plus endpoint is marked exactly when $b_u=0$. Thus $B^*=\{0^v\}$. Every subcube inside this singleton must fix all $v$ coordinates.

More generally, the projected condition at each node fixes the coordinate to zero with probability $f=1/L$, allows all colors with probability $g_u=(L-J_u)3(t_u-1)/(2Lt_u^2)$ and is impossible otherwise. Indeed an inactive external block has no marks. An internal block allows rejection exactly when its allowed set contains a pair crossing the test edge, and $2(t_u-1)$ of the $t_u^2$ pairs cross it. These conditions are independent. The coefficient of $z^r$ in $\prod_u(g_u+fz)$ gives the probability of a nonempty projection of minimum DNF width $r$.

The [approximation lemma](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/dnf.tex#L130-L152) may choose a fixed deletion set $B^0\subseteq B$ of baseline mass at most $(4dK)^{-v}$ before drawing $\kappa$. Condition on any injections realizing the event above. Average the internal allowed sets and sample $x$ uniformly from $\Sigma(0)$. At $u$ the density relative to the baseline is at most $2^{J_u}t_u^2\le K$ because $J_u-1$ entries are fixed empty and one is a fixed pair. This is the [paper's conditional density calculation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L157-L165). Consequently the probability that **all** of $\Sigma(0)$ was deleted is at most the probability a sample was deleted, at most $(4d)^{-v}$.

For every permitted pre-deletion, with probability at least $L^{-v}(1-(4d)^{-v})$, both sides of the required sandwich equal the singleton. No $k$-DNF can fit. This rules out an all-draw version of the lemma. The probability of the exhibited event is well below the actual allowance $2\cdot4^{-v}$. This OR gate is a test of the approximation step and does not decide matching.

For the [recursive labels in the proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/tex/matching.tex#L183-L189), the OR gate intersects the already trimmed rejection sets at its children. Fix $\rho$ as above. Take the union of all $v$ child deletions and the OR deletion. This union is fixed before $\kappa$ and has baseline mass at most $(v+1)(4dK)^{-v}$. The same density calculation shows that with probability at least $L^{-v}(1-(v+1)(4d)^{-v})$ some table in $\Sigma(0)$ survives them all while the raw projection is the singleton. Since the recursive sets are subsets of the raw rejection set, their two projections at the OR gate must again equal that singleton. This gives the same obstruction with the deletions at earlier gates included.

## Check against Lean

The [negative graph](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Inputs.lean#L181-L196) and [active pair](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/Encoding.lean#L35-L63) have the same ordinary-node behavior. Lean gives the closed hole an extra coordinate and ignores its negative table. Its marked block reveals its index, so the special eligibility rule uses that observed index. The OR example fixes the $2m-1$ ordinary coordinates and leaves the extra coordinate free. The [formal approximation predicate](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Lifting/Approximation.lean#L24-L36) explicitly allows exceptional layouts, and [the graph proof](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Graph/BlowUp.lean#L44-L76) uses it with $2m$ coordinates. The paper's numerical deletion calculation above concerns the paper's constants.

The [circuit definitions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Definitions.lean#L18-L65) count input gates and permit unbounded fan-in. The [main specifications](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/Statements.lean#L16-L31) use one explicit subcubic family and an eventual bound for every circuit at each sufficiently large size. Unused edge variables outside the host are always zero on the promised domain. [The final implications](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000153-matching-monotone-exponential/lean/MonotoneMatching/LowerBound.lean#L36-L61) pass from separation to matching on that host and then the complete graph. I found no stronger concealment assumption in this chain.

**Replay.** Run `python3 -B active_blocks.py` and compare [the log](active_blocks.log). The [checker](active_blocks.py) exhausts local observations for $d=2$, $J_H=J_P=2$, $L=4$, and 360,000 paired observations at $L=3$. It tests the monotone detectors, posterior weights, three quantifiers and OR projections with exact integer and rational arithmetic. These small instances test the encoding only. The general arguments are written proofs. This review inspected Lean source without rebuilding the upstream development.
