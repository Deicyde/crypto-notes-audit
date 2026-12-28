# Note 185 · What happens to every cut within the published factors?

**Any two qualifying cuts assign almost exactly half of the variable cliques to opposite sides.** Take one graph from the printed verifier and the other from the formal verifier with the alignment below. If each cut is within its own [headline factor][main] of its own threshold, the fraction $h$ of differing variable signs satisfies

$$
\left|h-\tfrac12\right|<2^{-49}.
$$

Either graph can use Minimum Bisection or Uniform Sparsest Cut. This holds after either global swap of sides. The [earlier example](../../v1-audit/185/Counts.md) fixed one particular printed optimum on a one-input circuit. Here both cuts can vary, including nonoptimal cuts on larger circuits.

This strengthens the impact assessment for [finding 111][shared]. Both theorems still hold. Each reduction requires an appropriate cut on its own yes-instances. Neither requires transferring cuts between reductions. The comparison has no implication for copies of these graphs after conversion to cubic graphs.

## Alignment and cost

Use an acyclic NAND circuit without primitive constants. Take the [same names, matrix spaces, certificate shift and coordinates][shared] for the two eight-test list verifiers. Use $q=\ell^2$, $\ell=2^j$ with $j\ge91$, including the [printed field][field]. Use the [exact scattered lists][list] with the two sets of equations. Undo any final variable numberings. A variable is a pair of a proof position and a quadratic Boolean function on symbols. The two [embeddings of the cube][cube] can differ. The lists need not have equal lengths. The comparison counts variable cliques once each. It identifies neither auxiliary vertices nor arbitrary unlabelled graphs. The [separate degree calculation](../counts185/README.md) concerns unlabelled graphs.

Use each graph's own row count $J$ including copies, total vertex count $T$ and baseline $H_0$ equal to the mean gadget constant plus $11/512$. Put $k=5610$. For a bisection let $e$ be its cut size divided by $J$, less $H_0$. For a proper sparse cut let $e$ be its sparsity times $T^2/(4J)$, less $2k^2+H_0$. On satisfiable inputs $e$ is the normalized excess over the optimum by the [exact cut estimate][opt].

Here are the parts of that estimate used below. With intact cliques and separate anchors, each cut decodes to a table $f$ with verifier rejection $\rho$, fraction of invalid blocks $\beta$ and cube prediction error $d$. It satisfies

$$
e\ \ge\ \rho/2048+d/10+\beta/200.
$$

For sparse cuts the smaller denominator when the variables are unbalanced pays for the pair term in the estimate. A split clique or joined anchors are excluded by the [threshold margins][opt]. For cuts within the stated factors these margins give $e<2^{-64}$, hence $\rho<2^{-53}$. The bounds apply to the [actual bisection threshold][bisection] and [actual sparsity threshold][sparse].

On a valid block the decoded sign function is evaluation at $f(x)$, up to a block sign. Write $A$ for the cut signs and $B$ for all the decoded signed characters. Up to one global sign, $A$ differs from $B$ on at most $4d$ of the variables since
$(1-|\mathbb E AB|)/2\le\operatorname{Var}(AB)/2\le4d$ by [the cube argument][opt]. On a block with two different valid symbols the signed characters disagree exactly half the time. Translation by a linear function that separates those symbols pairs agreements with disagreements. Thus, if $\Delta$ is the fraction of positions where the two decoded tables differ,

$$
\Delta\ \le\ \beta_P+\beta_L+2h+8(d_P+d_L).
\tag{1}
$$

This holds for either orientation, since multiplying a signed character by a global sign preserves the pairing.

## Sharpening the estimate for a decoded coordinate

The key issue is that the [decoder][decoder] initially gives an error of $2^{-17}$, too large for the claimed precision. We control errors concentrated on an exceptional set of vectors, even though the degree test never changes that vector.

Write a uniform place as $(M,v)$ with $M=(X,Y,Z)$. Consider either the first component compared with its repaired value $a(X)$, or the fourth compared with $\langle v,G(M)\rangle$. Let $E$ be the fraction of disagreements for that one component. The decoder gives $E\le2^{-17}$ and degree at most nine along at least $7/8$ of the relevant directions. We claim
$$
E\le 10\rho .
$$

* For the first component use rows indexed by $X$, with $Y,Z$ varying within each cell. For the fourth use rows indexed by $M$. In each case the column is $v$. Row and column indices are independent. Call a row high if its error density exceeds $1/16$ and a column high if its density exceeds $1/256$. The intersection has mass at most $4096E^2\le E/32$. Write $R,C$ for the masses of errors in low rows and in low columns. Thus $R+C\ge31E/32$.
* On an erroneous target in a low row the relevant [row test][row] rejects with probability at least $7/8$. For the first component the independent reference in the row is correct with probability at least $15/16$. For the fourth, the repaired function is additive in $v$. The two other vectors $w$ and $v+w$ are individually uniform, so the chance that either value is wrong is at most $2/16$.
* Fix a low column of density $b$. In its [degree test][row] the target is uniform in the full triple $M$. The sampled direction is good for the repaired function with probability at least $7/8$, independently of the target. For the first component only the first direction matters. Each of the ten offsets is [uniform nonzero][offset] and independent of the triple direction. The [bias bound][bias] and [second moment inequality][mix] applied to the error indicator on triples bound the probability that the target and a particular neighbor are both erroneous by $b^2+2^{-20}b$. Here the [product directions][product] retain the evasion parameter and $1/(q-1)\le2^{-20}$. We use all directions in this collision bound. If the target is erroneous, the direction good and all ten neighbors correct, [interpolation][interp] must reject. The resulting degree rejection in this column is at least $(7/8-10(1/256+2^{-20}))b$.

After averaging, the two distinct branch rejections together are at least
$(7/8-10(1/256+2^{-20}))(31/32)E\ge4E/5$. Their sum is at most $8\rho$, proving the claim even at zero error.

## Applying the two identities

By the [identity argument][shared] the repaired pairs solve their respective identities exactly. If the two repaired first functions differ, the [distance lemma][distance] bounds agreement of their first coordinates by $18/q$. If they coincide, the repaired certificate functions must differ. They coincide as vectors on at most $18/q$ of triples. At every other triple their dot products with uniform $v$ coincide with probability $1/q$. Thus there is always one coordinate with repaired agreement at most $19/q$. The new estimate gives
$$
1-\Delta\le19/q+10(\rho_P+\rho_L).
$$
Combining with (1) in both orientations gives
$$
\left|h-\tfrac12\right|
\le \frac{19}{2q}+\sum_{i=P,L}\big(5\rho_i+\beta_i/2+4d_i\big)
\le\frac{19}{2q}+10240(e_P+e_L)<2^{-49}.
$$

## What if both cuts compromise?

For arbitrary cuts of the required types with intact cliques and opposite anchors, even far beyond the thresholds, there is a second bound
$$
16384(e_P+e_L)+4h\ \ge\ 1-\frac{2\ell+13}{q}\ >\ 1-2^{-89}.
$$

In the [five-test comparison](../robust184/README.md#reducing-to-three-arbitrary-functions), use the three consistency tests and printed vanishing test on $f_P$. Replace the formal vanishing test on $f_P$ by that on $f_L$. It uses [only two distinct possible addresses][vanish], $(M,v)$ and $(M,v+Z(M))$, both uniform. The probability of a changed result is at most $2\Delta$, whether or not those addresses coincide. The comparison therefore gives
$1-(2\ell+13)/q\le8(\rho_P+\rho_L)+2\Delta$. Substitute (1) and the two penalties. No common choice of decoder, cube law or tie-breaking enters this bound.

For **identical variable signs** on a satisfiable input, the minimum combined excess belongs to $((1-2^{-89})/16384,1/16384]$. To see the upper bound, use the [honest proof][honest] of the printed construction on both sides. It has the shared degree guarantee, so both [cube recoveries][recovery] are exact. All seven shared tests pass. Only the formal vanishing branch can reject, with weight $1/8$. The [trace check][trace] detects half those failures and the constraint branch has weight $1/512$. The gadget charges half this extra violation rate. Block means vanish, the pair term averages to zero, and the [reflection and balancing argument][opt] still works because translating every base polynomial by one complements every sign regardless of which constraints fail. This gives $e_P=0$ and $e_L\le1/16384$.

## Reproduction and limits

Run `sh replay.sh` with Lean 4.34.1 and Python 3. [Slices.lean](Slices.lean) checks the finite rectangle count including repeated cells, the local identities and the arithmetic from the conditional collision bound through the refined error. [Cuts.lean](Cuts.lean) checks the sign comparison, the two-address replacement and the two final inequalities from the stated estimates after clearing denominators. See [18 axiom reports](expected.log) and [the second run](verified.log). [Python](check.py) checks 24,576 small error decompositions, all 112 signed pairs of distinct evaluations in dimension three and the [numerical margins](expected-python.log). The probability arguments, use of the upstream decoders and passage to graph costs are written deductions. This standalone check does not compile the original projects.

[shared]: ../../v1-audit/184/Shared.md
[opt]: ../../v1-audit/185/Optima.md
[main]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Statements.lean#L14-L35
[field]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/parity.tex#L128-L132
[list]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L54-L79
[cube]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/Cubes.lean#L60-L77
[bisection]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Bisection.lean#L19-L25
[sparse]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/SparsestCut.lean#L78-L92
[decoder]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Decoding.lean#L69-L105
[row]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L35-L53
[offset]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Tests/Interpolation.lean#L98-L119
[bias]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Directions/Mixing.lean#L159-L179
[mix]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Directions/Mixing.lean#L76-L88
[product]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Directions/Evading.lean#L40-L48
[interp]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Tests/Interpolation.lean#L51-L58
[distance]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Tests/Distance.lean#L24-L44
[vanish]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Verifier/Tests.lean#L99-L104
[honest]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000184-pcp-by-determinants/tex/pcp.tex#L53-L63
[recovery]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity.lean#L35-L44
[trace]: https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Parity/FirstGap.lean#L97-L123
