# Reproducing the Lean specification review

The reviews use [a9d52cd52f439085d5bcb306a8c318cd258878e9](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). The upstream checkout and compiled binaries are excluded.

## December 27 theorem rechecks

The [automata comparison for Note 165](audit-dec27/format165/README.md#replay) checks the set of changed answers, two repaired languages and the full format test with 40 Lean reports, including ten from the earlier reduction. Independent calculations cover 300,972 pairs of small inputs, eight short examples and 513 loop counts.

The [verdict comparison for Note 165](audit-dec27/budget165/README.md#replay) gives 10 Lean reports including the earlier two-deadline lemma. It checks 87,423 length and deadline pairs independently.

The [direct recheck of Note 165](audit-dec27/native165/README.md#replay) gives 100 Lean reports. One module imports both speedup proofs. Separate modules rebuild Theorem 1.1, Corollary 1.2 and the automata result from weaker hypotheses without importing the proofs of those theorems.

The [local test in Note 142](audit-dec27/pole142/README.md#replay) checks 67 pinned source files in six groups and then 27 Lean reports, including the application of the proof of Theorem 1.1.

The [counting comparison for Note 151](audit-dec27/mod151/README.md#replay) replays 52 Lean reports in batches. It also checks 32,886 length and modulus pairs and 786,390 input and deficit pairs independently.

The [simultaneous basis check for Note 219](audit-dec27/bounded219/README.md#replay) builds PolyhedronDiameter.Main and checks 40 Lean reports. The integer calculations check every retained label for three box and four polygon examples. General geometric arguments are written proofs.

The [success quantifier check for Note 206](audit-dec27/card206/README.md#replay-and-limits) uses the original decoder module for 42 Lean reports and independently checks 662,349 query sets. The transfer of the asymptotic conclusion takes the source length statements as inputs.

The [partial matching comparison for Note 154](audit-dec27/partial154/README.md#replay-and-limits) replays the prior nine reports and adds 25. Exact tests cover 195,584 partial matching and row pairs on eight vertices, three graph constructions and two sign computations. The full local symmetry bound is a written proof.

The [guarded arithmetic proof for Note 173](audit-dec27/active173/README.md#replay) recompiles the two earlier comparisons and verifies 51 further reports, including the modified induction proof and the two search relations. Use a full audit checkout.

The [arithmetic comparison for Note 173](audit-dec27/arith173/README.md#replay) compiles 42 upstream modules, repeats the previous 101 reports and checks 114 new results. A separate integer check enumerates the 56,760 first-lift indices and tests the exact recurrence at 32 inputs.

The [printer and four separation proofs for Note 173](audit-dec27/print173/README.md#replay) recompile the 38 upstream modules for the propositional theorems, match the previous 101 reports and check 69 additional results. Run from a full audit checkout with the pinned Shared modules built.

The [clause and proof comparison for Note 173](audit-dec27/trim173/README.md#replay) has 101 Lean reports on the original definitions and an independent numerical check on 924 triples. The file lists the pinned Lake dependencies and replay commands.

The [finite cover recheck for Note 194](audit-dec27/finite194/README.md#replay-and-limitations) compares 84 Lean reports and checks the integer matrices and permutation actions. Supply the pinned source checkout to the runner. The regular-cover lower bound explicitly assumes a cited fact about small finite simple groups.

The [binary necessity and equivalence check](audit-dec27/pair141/README.md#replay-and-scope) rechecks all 31 reports of the upper package and six conditioning results, with 16 more for the paired-variable construction. The final Lean equivalences no longer take a lower-bound witness hypothesis.

The [binary prime cutoff for Note 141](audit-dec27/limit141/README.md#verification-and-scope) adapts the pinned induction and checks 31 reports. The proof uses the original acceptance and level definitions. The standalone upper package takes a specified witness premise for its converse.

The [decision-tree comparison for Note 140](audit-dec27/round140/README.md#reproduction-and-scope) has 81 distinct Lean reports. The ordered selector argument uses written proofs and exhaustive small-instance checks. The combined runner includes two repeats of the 11 upper-bound reports.

The [cubic cut check for Note 185](audit-dec27/cubic185/README.md#reproduction-and-limits) checks 24 Lean reports and the two-vertex graphs. Assignment recovery and the query lower bound also use written proofs.

The [wiring recheck of Note 172](audit-dec27/impact172/README.md#replay-and-scope) extracts the relevant declarations and checks 14 Lean reports. The choices of wires in the repaired stack are written arguments.

The [three-value comparison for Note 141](audit-dec27/local141/README.md#replay-and-limits) has 25 Lean reports and checks integer weights for all 45 targets at level two. The upper bound uses a written induction and Barto’s theorem on relational width.

The [matrix and scalar comparison in Note 208](audit-dec27/rank208/README.md#replay-and-limits) includes 74 Lean reports, exact computations over two fields, and all 1,024 scalar fillings with the 22 prescribed values. The all-field classification also uses written arguments.

The [acyclicity comparison for Note 155](audit-dec27/model155/README.md#replay-and-proof-boundary) checks 18 Lean reports and an explicit four-word program on all 65,536 inputs. The general network construction and asymptotic estimates are written arguments.

The [even-length comparison for Note 146](audit-dec27/main146/README.md#replay) verifies ten Lean reports, including both equivalences for the source statements. A one-gate example checks all 64 input pairs.

The [binary prices test for Note 154](audit-dec27/lifts154/README.md#verification-and-limits) checks nine Lean reports on the original slack matrix and compares all 32,832 binary prices at orders four and six and two kinds of finite slack calculations. Theorem 5.3(a) supplies the rank bound as a premise.

The [edge incidence check for Note 218](audit-dec27/cover218/README.md#verification) verifies 13 Lean reports and tests all real equation traces through dimension three. The numerical conclusions use the upstream lower bounds as explicit premises.

The [graph recovery test for Note 180](audit-dec27/homology180/README.md#replay-and-limits) checks 73 Lean reports, including an equivalence on the original graph relations and matrix forms. Three independent finite calculations test the two constructions and the loss of information on discarding the addition law.

The [support equality check for Note 214](audit-dec27/exact214/README.md#reproduction-and-limits) verifies 21 Lean reports including downstream specializations and replays the finite coefficient checks.

The [five-cubes check for Note 212](audit-dec27/form212/README.md#replay-and-limits) rebuilds ten source files in a bundle and checks seven Lean reports including the sharp minimum in degree four. Exact rational elimination checks the ranks, determinants and coefficient certificates separately.

The [stabilization clock test for Note 160](audit-dec27/time160/README.md#verification-and-limits) replays the earlier evaluator and constructor simulation, then checks 19 further Lean reports. The alternating and clock lower bounds are unconditional. The implementation of the RAM signal is a written argument.

The [five-bit minimum check for Note 209](audit-dec27/minimum209/README.md#replay-and-limits) verifies 14 Lean reports including the six forced masses. An exact integer checker verifies 45 small truth-table classes and joins all passing faces through six variables.

The [positive-volume check for Note 206](audit-dec27/region206/README.md#replay-and-limits) verifies 12 Lean reports with the original decoder definitions, a finite grid lemma and a transfer to the length bound.

The [coordinate comparison for Note 220](audit-dec27/quantum220/README.md#scope-and-replay) checks 16 Lean reports against the pinned state, marginal, entropy and cone definitions.

The [linear correction check for Note 205](audit-dec27/revisit205/README.md#reproduction-and-scope) replays 22 Lean reports, two transfers from the source rank estimates, a five-symbol example and 101,931 tests with binary generator matrices.

The [covering-radius check for Note 215](audit-dec27/check215/README.md#replay) checks the copied definitions and corollary against the pinned Git objects, then verifies six Lean reports including attainment and both directions of the comparison.

The [full conditioning check for Note 211](audit-dec27/transfer211/README.md#replay-and-limits) imports the original construction bundled from 22 pinned source files. Ten Lean reports cover uniqueness, support, both entropy estimates and the projection to the recorded family.

The [relabeling check for Note 185](audit-dec27/recheck185/README.md#checks-and-scope) has 21 Lean reports and five finite tests. The alignment and degree arguments apply these calculations to the verifier and cut estimates in the earlier reports.

The [witness comparison for Note 209](audit-dec27/new209/README.md#replay-and-limits) checks six source excerpts, 15 Lean reports and exact expansions on 17 bits. The products for the two winning guesses and the products of stepwise maxima are evaluated separately.

The [finite maximum and erasure check for Note 201](audit-dec27/finite201/README.md#replay-and-limits) uses the upstream declarations and the earlier finite LP comparison. Nine Lean reports include an unconditional maximum theorem and a transfer from the stated curve and erasure results.

The [conditional parity proof for Note 196](audit-dec27/rare196/README.md#reproduction-and-limits) checks 26 Lean reports and 7,350 target probabilities. It uses the original probability definitions and takes the signatures of two upstream mixing results as premises for the length calculation.

The [degree-nine recheck for Note 203](audit-dec27/graph203/README.md#verification-boundary) gives seven Lean reports on the algebraic steps and finite checks on both code families. The field tower argument, graph identifications and counting are written proofs.

The [Note 204 rejection check](audit-dec27/optimal204/README.md#reproduction-and-limits) gives 20 Lean reports on the numerical bounds for the specified independent test and a correlated test. The connection to Theorem 7.1, the averaging argument and the limiting quantifiers are written proofs.

The [valid RAM call recheck for Note 160](audit-dec27/alt160/README.md) gives 13 Lean reports including totalization and strictness for a fixed record. The replay uses the earlier checked strict QBF reduction.

The [length equality check for Note 192](audit-dec27/fan192/README.md#reproduction-and-limits) gives 73 new Lean reports, five replays and finite checks of the translation and its limit. The source fragments are checked against the pin. Iteration over components and the undecidability transfer are written arguments.

The [layer invariant check for Note 178](audit-dec27/layer178/README.md#replay-and-scope) gives 21 Lean reports on the actual source group, row update and component predicates. The running-time variant remains a written argument.

The [explicit sampler check for Note 159](audit-dec27/recheck159/README.md#replay) has 13 Lean reports, nine finite comparisons and 1,080 congruence tests. The path interpretation of the count and the application to adaptive draw budgets are written arguments.

The [section recheck for Note 189](audit-dec27/recheck189/README.md#replay-and-limits) gives five new Lean reports, eleven replays and the previous finite calculations. The construction of the universal central extension and transfer of undecidability are written arguments.

The [finite circuit replacement for Note 176](audit-dec27/saturate176/README.md#reproduction) checks 36 Lean results against the pinned program and circuit definitions. These include the compact replacement, separation and all simultaneous comparison statements. The later graph application is written.

The [query threshold check for Note 168](audit-dec27/law168/README.md#what-was-checked) gives 17 Lean reports, 16,369 ranks and 336 exact margins. Coupling and application of the source resistance theorem are written arguments.

The [uniform RAM verifier recheck for Note 165](audit-dec27/uniform165/README.md#reproduce-and-scope) has 31 Lean reports including 12 replays, 2,925 parameter tuples, 104,640 input reads and 2,728 operand tuples. The physical compiler is a written construction.

The [minimal encoding check for Note 169](audit-dec27/minimal169/README.md#replay-and-scope) gives 25 Lean reports and tests all 1,020 deletions across four examples. The full wiring, proof transfers and resource bounds are written arguments.

The [coefficient ring classification for Note 141](audit-dec27/rings141/README.md#replay) has 16 Lean reports against the original algorithm, statements and local flow construction. The transfer of sufficiency takes the original correctness conclusion as an explicit hypothesis.

The [depth budget comparison for Note 147](audit-dec27/clamp147/README.md#replay-and-scope) includes 29 Lean reports using the original parity module, including a replay of the earlier digit construction. The three-bit threshold and counterexamples at every width use the source real-power expression.

The [binary prime test for Note 141](audit-dec27/binary141/README.md#replay-and-scope) includes 20 Lean reports, 3,370 signed fixing tests and 3,018 conflicting pair targets. The arbitrary-level construction uses the source flow theorem and a written conditioning proof.

The [witness transfer for Notes 184 and 185](audit-dec27/decode184/README.md#checks) has 24 Lean reports, including opposite CircuitSAT answers for two orderings of a three-gate graph. The full probability, graph and complexity arguments are written proofs.

The [Note 216 probability comparison](audit-dec27/smooth216/README.md#reproduction-and-limits) has 17 Lean reports and independent checks of 4,356 covariances and 780,333 ordered pairs. The Gaussian comparison and bisection argument are written proofs.

The [direct cubic test for Note 210](audit-dec27/test210/README.md#replay) uses 51 Lean reports with independent integer counts. The identification with polynomial functions and the cube moment identities in the refined estimate are written arguments.

The [near-one analysis for Note 210](audit-dec27/near210/README.md#replay-and-scope) has 27 Lean reports including simultaneous correction of multilinear phases and exponent transfer using the original statements. The norm estimates and integration in arbitrary dimension are written arguments, with separate exact finite tests.

The [two-query completion for Note 156](audit-dec27/refine156/README.md#evidence-and-limits) has 12 Lean reports and 332,016 finite table and sample comparisons, plus exact counts at 576 blocks. The probability estimates and the link to the source trial are written arguments.

The [advice comparison for note 148](audit-dec27/witness148/README.md#replay-and-limits) gives 44 Lean reports including the actual predicate for shallow machines, the test on a free table, a finite probability comparison and a count of admissible target vectors. Exact finite tests cover the tables at widths two and three.

The [exact depth test for note 171](audit-dec27/bare171/README.md#replay-and-scope) compiles the original Shoenfield system, rechecks the two modified systems and adds 33 reports for the lower and upper bounds and the finite sample comparison.

The [three-function check for note 147](audit-dec27/triple147/README.md#replay-and-scope) regenerates elementary proof terms from two certificates and verifies the unate theorem in Lean. It needs only the pinned Lean release and Python.

The [two-gate calculation for note 147](audit-dec27/grid147/README.md#checks-and-limits) checks the row inequalities and permitted changes of order. Its independent replay tests 57,471,561 pairs in each of three orientations.

The [integer grid for note 183](audit-dec27/round183/README.md#checks-and-limits) checks ten Lean reports and both cutoffs on 167,797 squared distances. Run the included script with Lean 4.34.1 and Python.

The [sign-only reduction for note 174](audit-dec27/signs174/README.md#replay-and-limits) checks the transfer in both proof systems, clause profiles, exact tape distances and size estimates. The fresh replay includes 52 Lean reports and a 9,374-clause test.

The [independent-source review for note 197](audit-dec27/columns197/README.md#replay-and-limits) has 16 Lean reports using the original probability and entropy predicates. Separate exact tests cover 65,536 functions on four rows and four columns.

The [normal core comparison for note 195](audit-dec27/core195/README.md#replay-and-limits) has 30 Lean reports on the free-group actions and recovery from small sets of colors, with 516 additive lifts and a noncommutative example of image order 2,048. The infinite construction is a written argument.

The [finite random tape argument for note 164](audit-dec27/clock164/README.md#replay-and-limits) has 39 Lean reports on hitting times, Fourier inversion, the coefficient estimate and the program compiler. Exact and numerical checks cover 192 cases. The deduction of the read bound is written.

The [fixed point comparison for note 141](audit-dec27/path141/README.md#replay-and-limits) has 62 Lean reports using the source algorithm, plus finite checks on 4,441 scopes and 14,769 transition inputs. The numerical thresholds specialize a proof for all levels of at least three.

The [dimension and rounding checks for note 198](audit-dec27/affine198/README.md#reproduction-and-limits) include 14 Lean reports and 420 admissible cases. The cutoff concerns the proof conditions for the chosen parameters. The comparison to the real-valued bounds is by hand.

The [chain equivalence check for note 194](audit-dec27/wall194/README.md#replay-and-limitations) includes 13 Lean reports on the algebraic implications and two examples. The passage from the source topology to those hypotheses is by hand.

The [set calculus check for note 173](audit-dec27/clauses173/README.md#replay) uses the source defender interface for 15 Lean reports. Translating gate sets, mapping inputs and bounding the printed construction size are written arguments.

The [endpoint comparison for note 163](audit-dec27/edge163/README.md#replay-and-limits) checks 17 Lean reports with the source machine and simulation predicates. It treats the general implication for arbitrary problems. It leaves the SAT endpoint open.

The [table size check for note 160](audit-dec27/alternation160/README.md#reproduction-and-limits) has 13 Lean reports on the counts and padding inequalities. The connection to the printer, its running time and the bit upper bound are written arguments.

The [verifier comparison for note 156](audit-dec27/steps156/README.md#replay-and-limits) checks 13 Lean reports including both line tests and the circuit conversion. The example and the final asymptotic transfer are described separately.

The [repetition check for note 184](audit-dec27/coupling184/README.md#verification) runs ten standalone Lean checks. The sampling inequalities and prior uniform bounds are inputs. The circuit translation and correspondence to the class verifiers are written arguments.

The [matrix comparison for note 148](audit-dec27/aff148/README.md#replay-and-limits) checks 17 Lean reports, all 625 two-by-two matrices over the field of five elements and all 70 Boolean quadratic tables on three bits over that field. The affine decomposition and the transfer to the weighted sums are written proofs.

The [degree and rank comparison in note 161](audit-dec27/rank161/README.md#replay-and-limits) checks 23 standalone Lean reports and 739 finite families. Connecting the models to the source and assembling the multivariate rank formula are written arguments.

The [matching calculation for note 149](audit-dec27/precision149/README.md#reproduction-and-limits) checks seven Lean reports. Applying the smaller degree and denominator premises to the upstream construction, and excluding the earlier gate by restriction, are written steps.

The [search and orbit comparison for note 190](audit-dec27/halts190/README.md#verification-boundary) checks 20 standalone Lean reports on search, partial bijections and paths. The application to the evaluator, computability and subgroup membership is by hand.

The [game comparison in note 175](audit-dec27/winner175/README.md#independent-finite-check) checks 14 Lean reports on the position updates and ten finite cases. The general query count and its comparison with the time guarantee are written arguments.

The [local reduction for note 163](audit-dec27/word163/README.md#what-lean-checks) uses 12 Lean reports on the original length and bit predicates. The overhead bounds, encoding compositions and use of length advice are written arguments.

The [address and output comparison for note 162](audit-dec27/runs162/README.md#replay-and-limits) checks 16 Lean reports on the original instructions, 85,995 word and modulus pairs, 512 prime sets and four gap sequences. The counting proof and two fixed programs are analyzed by hand.

The [sphere construction in note 189](audit-dec27/discs189/README.md#verification-boundary) has 15 standalone Lean reports on words, the group calculation and paired chains. The topological and computability arguments are by hand.

The [proof-system comparison for note 170](audit-dec27/depth170/README.md#replay) checks 17 Lean reports under the indicated rule conditions and nine finite cases. The matching bound, choice of schemes and exact simulation cost are written proofs.

The [actual probe counts in note 145](audit-dec27/probes145/README.md#replay-and-scope) include 12 Lean reports on path truncation and the budget estimates. The distributional deduction uses the original rare circuit bound by hand.

The [agreement estimates for note 143](audit-dec27/bias143/README.md#replay-and-limits) include 21 Lean reports, 4,358,144 simultaneous changes of the two views and 768 risk calculations. The simultaneous probability bound and transfer through the circuit proof are written arguments.

The [cyclic coverage comparison for note 213](audit-dec27/weights213/README.md#recheck-and-replay) has 23 Lean reports for packing, shared positions, normalized lists and finite coefficient tests. The group-ring and main-theorem comparisons are written.

The [threshold check for note 174](audit-dec27/sharp174/README.md#replay-and-limits) has 19 Lean reports on the deterministic tree construction and support invariant, plus 2,761,008 proper-subfamily checks. The probabilistic proof and asymptotic comparison are written.

The [title-case check for note 174](audit-dec27/cores174/README.md#replay-and-limits) builds seven pinned modules, checks 20 Lean reports and counts exact solution sets at ten small sizes. The limiting probability argument is written.

The [basis and advice comparison for note 164](audit-dec27/advice164/README.md#replay-and-limits) has 14 Lean reports and tests all ordered bases through dimension four. The field and advice arguments use written deductions from the finite steps.

The [parity wiring check for note 217](audit-dec27/layers217/README.md#replay-and-limits) has 19 Lean reports, including pruning with the pinned circuit definitions. Finite checks include 1,353,400 signed triples of four-bit derivative masks. The general chain and endpoint arguments are written proofs.

The [resolution and table check for note 153](audit-dec27/cover153/README.md#replay-and-limits) has 24 Lean reports against extracted definitions. It tests all 512 normalized two-name families, the two smallest table lengths and the extremal layers on five, seven and nine variables. The strategy analysis is a written proof.

The [conditional overlap analysis for note 171](audit-dec27/overlap171/README.md#consequence-and-verification-boundary) checks 16 Lean reports. The field instantiation, random signs and asymptotic consequences use written arguments.

The [triangle solver comparison for note 187](audit-dec27/weak187/README.md#reproduction-and-limits) includes 24 Lean reports, complete lifting counts at 5,782 small triangles and 6,912 clock margins. The uniform RAM simulation and asymptotic argument are written out.

The [surface domain check for note 180](audit-dec27/surface180/README.md#verification-boundary) has 15 Lean reports covering the finite pairings and conditional statements about representations. The bridges to the original topology results are written deductions.

The [round comparison for note 168](audit-dec27/rounds168/README.md#replay-and-limits) has 20 Lean reports. Pass the pinned upstream checkout to the runner to reproduce the history ranks. The applications to the full query distributions and quantum states use written arguments.

The [coloring check for note 216](audit-dec27/scale216/README.md#replay-and-limits) has 13 Lean reports using an unchanged copy of the message update. The Gaussian continuity and graph variance arguments are written out. The new cutoff is located in an interval.

The [two-cut comparison for note 185](audit-dec27/paired185/README.md#reproduction-and-limits) includes 18 Lean reports and checks 24,576 decompositions of small error sets. The decoder, mixing and transfer to cut guarantees are written deductions from the cited estimates.

The [graph threshold check for note 185](audit-dec27/counts185/README.md#reproduction-and-limits) includes 16 Lean reports and exact counts at 159 field powers. The graph interpretation and probability bounds are written deductions for the concrete generators before the cubic conversion.

The [masking comparison for note 172](audit-dec27/lifting172/README.md#replay-and-limits) has 33 Std reports and 21 reports under direct imports, with 19 in common. A separate calculation checks the mask wiring. The choice of gate occurrences, the generator property and the size estimates are related to the source in writing.

The [shared table bound for note 184](audit-dec27/robust184/README.md#reproduction-and-limits) has 21 Lean reports, 110,592 coefficient checks and 669 incidence counts. The application of the source distance estimate and the verifier coupling are written arguments.

The [six-constraint check for note 184](audit-dec27/common184/README.md#reproduction-and-limits) gives nine Lean reports on the two slices, the conflict and all six deletion witnesses. The alignment with the actual table positions is written out.

The [output name check for note 174](audit-dec27/names174/README.md#reproduction-and-scope) has 31 Lean reports using the pinned proof rules, coding and machine clock. The general polynomial-time equivalence is a written argument.

The [prime tests for note 141](audit-dec27/primes141/README.md#reproduction-and-limits) give 14 Lean reports, two independent calculations on 16 finite instances and 12 inversion checks. The general reconstruction and the application to the main theorem are written arguments.

The [automata check for note 166](audit-dec27/live166/README.md#reproduction-and-limits) has 31 Lean reports, exact state counts through nine lanes and 58,296 finite subspace checks. The conversion of accepting paths, duality and the general state counts use written arguments.

The [group construction check for note 193](audit-dec27/sofic193/README.md#reproduction-and-scope) gives 27 Lean reports on cancellation, the motion estimates and the cyclic construction. The group and hyperbolicity arguments use the upstream results in writing.

The [matrix membership check for note 191](audit-dec27/product191/README.md#replay-and-limits) has 26 Lean reports, exact rational products on 64 paths, 32 damaged paths, 1,885 short words and 63 vector matches. The reductions and exclusion of all competing words are written arguments.

The [average sorting check for note 139](audit-dec27/bit139/README.md#reproduction-and-limits) has 22 Lean reports and an exact test of 35,010 colorings and a four-row sorting circuit. The full probability and circuit argument is a written deduction from Theorem 7.4.

The [answer alphabet check for note 140](audit-dec27/query140/README.md#verification-and-limits) has 31 Lean reports including pruning on the original tree type, plus exact rational and majority checks. The quantum constructions and the packing argument are written out.

The [sorting and solving check for note 139](audit-dec27/sort139/README.md#replay-and-limits) has 19 Lean reports and tests elimination on 12,800 small masks and 24 masks of the transcribed construction. The rank and probability estimates are written proofs.

The [quantum gate comparison for note 139](audit-dec27/channel139/README.md#replay-and-limits) has 14 Lean reports. The locality, dilation and circuit simulation arguments are written proofs.

The [lookup language check in note 139](audit-dec27/lookup139/README.md#reproduction-and-limits) gives 21 Lean reports and tests address shuffles, data bits and header lengths. The application of the predictor theorem and the asymptotic bounds are written proofs.

The [purification check for note 220](audit-dec27/entropy220/README.md#verification-and-scope) has 27 Lean reports and a sparse coefficient check of the reduced inequality. The connection to quantum states is a written argument.

The [essential-cover check for note 218](audit-dec27/covers218/README.md#verification-boundary) has 16 Lean reports and tests every candidate extremal support through dimension five. The equality classification is a written proof.

The [finite linear program for note 201](audit-dec27/tail201/README.md#reproduction-and-limits) has seven Lean reports, 231 pairs of exact certificates and a check of 17,576 matrix minors. The all-length size bound is a written proof.

The [graph-solver check for note 178](audit-dec27/rows178/README.md#reproduction-and-limits) gives 16 Lean reports on the directed identities and column orbits. The group and running-time arguments are written proofs.

The [fixed-field check for note 208](audit-dec27/new208/README.md#what-was-verified) has 42 Lean reports, an exhaustive scan through four bits and exact first-level sums on 34,849 bits.

The [two witnesses to Theorem 1.2 in note 162](audit-dec27/hard162/README.md#reproduction-and-limits) have 29 Lean reports, seven source comparisons and finite checks of first halts, suffixes and balancing. The uniform simulation and asymptotic strengthening are written arguments.

The [hypercube slicing check for note 217](audit-dec27/planes217/README.md#checks) gives 12 Lean reports and exact degree averages over 100,000 exponent vectors.

The [rank stability check for note 210](audit-dec27/rank210/README.md#verification-boundary) gives 22 Lean reports and finite checks of the small orders, minimizers and exceptional sets. The matrix arguments are written proofs.

The [integer-polynomial comparison for note 149](audit-dec27/new149/README.md#reproduction-and-limits) includes 24 Lean reports on an independent model and a comparison on all 65,536 Boolean tables of four inputs. The translation and probability estimates are written out.

The [additional syntax check for note 160](audit-dec27/again160/README.md#verification-boundary) uses 20 Lean reports and a direct encoder for 14 outputs. The multitape construction and composition with the earlier reductions are written arguments.

The [oracle comparison for note 148](audit-dec27/law148/README.md#reproduction-and-scope) includes 22 Lean reports, exact Walsh counts and 17,280 quantified games. The separate probability argument distinguishes averaging over unary inputs from averaging over all strings.

The [parity comparison in note 147](audit-dec27/agreement147/README.md#reproduction-and-scope) includes 40 Lean reports and a separate two-report test on six bits. The nine-gate probability and 22-gate exact construction use the upstream definitions. Python checks the gates at every weight and on 765 small truth tables.

The [subset-sum comparison for note 213](audit-dec27/new213/README.md#verification-boundary) includes 14 Lean reports and a check of all 65,536 assignments and 800 single-bit restrictions of the target indicators.

The [fixed-list check for note 212](audit-dec27/new212/README.md#what-was-checked) contains 11 Lean reports and a rank calculation over all 256 two-by-two matrix pencils with two operators fixed. The field transfers and module argument are written out.

The [optimal test comparison in note 176](audit-dec27/full176/README.md#reproduction) uses 20 Lean reports and finite enumeration. The general rank arguments and transfer to the original circuit theorem are given in writing.

The [depth-two preprocessing check for note 146](audit-dec27/bridge146/README.md#reproduction-and-limits) uses 29 Lean reports including a 51-gate circuit in the original model. Python reconstructs the 50 subspaces and checks all 4,096 input pairs.

The [graph isomorphism comparison in note 178](audit-dec27/guess178/README.md#reproduction-and-scope) checks ten reports using the original oracle and Turing machine predicates. The [full Lean proof](audit-dec27/joint178/README.md#replay) rebuilds the earlier ten reports and checks 22 more, through the modified group recursion and the final machine. Use a full audit checkout.

The [circuit check in note 176](audit-dec27/max176/README.md#reproduction-and-scope) uses the original gate and node definitions, 11 reports and five finite graph counts. Instantiation of the node bound and the general counting proof are written out.

The [rank logic comparison in note 141](audit-dec27/copies141/README.md#reproduction-and-scope) checks 16 reports on the original linear systems and formula invariance. Two finite tests accompany the written criterion for general primes.

The [finite-family search in note 168](audit-dec27/families168/README.md#reproduction-and-limits) uses 25 Lean reports and exact edge tests through dimension seven. Geometric realization, the class count and the link to the upstream query model are given in writing.

The [universal-first check for note 160](audit-dec27/universal160/README.md#replay) adds 11 Lean reports to the original 130. This pass reused the verified prerequisite build. The reproduction script includes both stages.

The [four-sphere move comparison in note 142](audit-dec27/peaks142/README.md#replay-and-scope) checks 20 Lean reports and two finite labelings. The geometric and computability inputs to the conditional proof are given in writing.

The [verifier repair in note 165](audit-dec27/repair165/README.md) checks 50 Lean reports. In that directory run `sh replay.sh /absolute/path/to/crypto-notes`. It builds the original WordRAM and compares the two generated definition files before checking the compiler and the equivalence for arbitrary source predicates. The connection to the real-valued ceiling is a written argument.

The [missing-period comparison in note 181](audit-dec27/residues181/README.md#replay-and-scope) uses 20 Lean reports, the pinned example code and all 59,049 orbit-count profiles through period ten. The proof upgrade to exact residues is a written argument.

The [matrix dimension selection in note 157](audit-dec27/orders157/README.md#replay-and-scope) checks 12 reports on availability, growth and interval coverage. Oracle scheduling and the asymptotic counts are written arguments.

The [presentation check in note 169](audit-dec27/spelling169/README.md#replay) checks 13 reports about extended proofs using extracted definitions. The upper bounds and spelling arguments are written out.

The [grid calculation in note 183](audit-dec27/grid183/README.md#replay) checks ten reports on moments, tail counts, integer block sizes and exponent comparisons. The application to the matrix dimensions is written out.

The [restriction rates check in note 151](audit-dec27/majority151/README.md#replay) builds the upstream formula definition and checks six reports on exact minimum sizes, restriction recovery and constants.

The [number sorting check in note 145](audit-dec27/packed145/README.md#replay-and-scope) compares 13 Lean reports on packing and injectivity. The transfer to the circuit model and asymptotic bounds are written proofs.

The [RAM quantifier comparison in note 187](audit-dec27/local187/README.md#reproduction-and-limits) builds the original WordRAM module and checks eight reports on the finite table compiler, its running time and the common-cutoff equivalence.

The [row-size check for note 167](audit-dec27/choice167/README.md#reproduction-and-scope) checks eight Lean reports and compares the pair algorithm with exhaustive solutions of 16,007 systems. The program implementation and application of the grid theorem are written proofs.

The [edge-input check for note 153](audit-dec27/matching153/README.md#verification-boundary) contains 18 Lean reports and 36,864 finite projection tests. The global assembly, connectivity, space and lower bound arguments are written out.

The [hypergraph comparison for note 188](audit-dec27/bias188/README.md#reproduction-and-scope) checks the original formal extension in Lean and compares finite graph restrictions and held-out scores. The spectral analysis is a written proof.

The [parameter comparison in note 144](audit-dec27/length144/README.md#reproduction-and-limits) checks 18 reports on the integer conditions for both schedules and one exact finite example.

The [row comparison in note 177](audit-dec27/weight177/README.md#reproduction-and-scope) checks 17 arithmetic reports and five finite examples. The rounding argument, graph construction and transfer to the main bounds are written out.

The [rank test comparison in note 159](audit-dec27/barrier159/README.md#reproduction-and-limits) checks eight finite estimates. The application to the program, the minimax argument and the support bound are written proofs.

The [circuit lower bound comparison in note 156](audit-dec27/runs156/README.md#reproduction-and-scope) checks 24 reports on the simultaneous intervals, proof interfaces and a counterexample to a weaker quantifier argument. The application of the original lemmas is written out.

The [fixed subgroup and list comparison in note 190](audit-dec27/fixed190/README.md#reproduction-and-scope) checks six reports on the original word problems and generating tuples.

The [decoder and selected-language comparison in note 158](audit-dec27/main158/README.md#reproduction-and-limits) checks 27 new reports and replays 12 earlier cutoff reports. The proof uses pinned extracts plus explicit hypotheses for the digit and indexing lemmas.

The [read and randomness comparison in note 164](audit-dec27/model164/README.md#reproduction-and-limits) checks 12 reports using the pinned branching program definitions with Boolean labels. The probability argument is given in writing.

The [comparison of the two cubic families in note 150](audit-dec27/test150/README.md#consequence-and-verification) has 13 reports for the finite restriction and incidence arguments. The asymptotic thresholds are derived in writing.

The [critical fixed point check in note 205](audit-dec27/stable205/README.md#reproduction-and-scope) uses 16 Lean reports and two exact computations of corrector behavior.

The [tensor PCA check in note 188](audit-dec27/rotate188/README.md#reproduction-and-scope) compares 23 Lean reports and exact computations. The [list-weighting check in note 214](audit-dec27/lists214/README.md#reproduction-and-limits) compares 15 reports on the examples and the general proof’s finite steps. Both reports identify the remaining written arguments.

The [private and public transcript comparison in note 200](audit-dec27/coin200/README.md#reproduction-and-scope) checks 24 Lean reports against extracted rules with support predicates and replays an exact two-message calculation.

The [native check for note 143](audit-dec27/orbits143/README.md#reproduction-and-scope) adds seven reports on the original products of alternatives, separately from the Boolean model.

The [joint objective check in note 168](audit-dec27/joint168/README.md#replay-and-scope) compares 24 standalone Lean reports and exact finite calculations. The probability, quantum and asymptotic arguments are written proofs.

The [guard and tie check for note 175](audit-dec27/pair175/README.md#reproduction-and-limits) checks 47 Lean reports, using source excerpts for the refutation, solution relation and binary circuits.

The [view-size bound in note 161](audit-dec27/views161/README.md#reproduction-and-scope) checks 19 reports, importing the original two-block theorem.

The [search hierarchy test in note 173](audit-dec27/search173/README.md#reproduction-and-scope) uses six reports with the original arithmetic and decision-tree definitions.

The [RAM qualification for finding 17](audit-dec27/programs187/README.md#reproduction-and-scope) has 20 standalone Lean reports and exact tests including 49,152 relation and box pairs. The transfer of exponents and the simulation argument are written proofs.

The [correlation check for finding 110](audit-dec27/curve207/README.md#reproduction-and-scope) replays 18 Lean reports and two independent calculations. One evaluates the two shifted digits at 256 successive lengths in integer arithmetic. The other checks the Fourier expansion numerically.

The [sampling qualification for finding 108](audit-dec27/hist201/README.md#reproduction-and-scope) uses 15 Lean reports, exact variance checks over all subsets of three small cubes and a direct calculation of the optimal repair on three larger examples.

The [sumset partition](audit-dec27/orbits143/README.md#reproduction-and-scope), [permanent comparison](audit-dec27/diag155/README.md#limits-and-reproduction) and [distance layers](audit-dec27/paths219/README.md#reproduction-and-scope) include 18, 10 and 12 Lean reports respectively, with independent finite computations. The [automaton criterion](audit-dec27/reach165/README.md#reproduction-and-scope) checks 11 reports using the original membership module.

The [variable coverage check in note 154](audit-dec27/support154/README.md#reproduction-and-scope), [distance check in note 204](audit-dec27/expand204/README.md#replay-and-scope) and [common guess in note 209](audit-dec27/or209/README.md#reproduction-and-limits) each replay ten Lean reports. The first and last also check 128 layouts and 96,000 cases respectively.

The [error bound for finding 105](audit-dec27/cubic150/README.md#reproduction-and-scope) includes four finite Lean checks. The [decoder check for finding 106](audit-dec27/digits158/README.md#reproduction-and-scope) includes 19 reports on lengths, query limits and oracle dependence. Both use Lean 4.34.1 and Std.

The [equal-block comparison for note 161](audit-dec27/balance161/README.md#reproduction-and-scope) checks 15 reports, including the earlier one-product test. The [independent relator tests for note 189](audit-dec27/decision189/README.md#reproduction-and-scope) check three reports against the original group definitions.

The [compiler comparison for finding 98](audit-dec27/completion162/README.md#reproduction-and-scope) rechecks 20 Lean reports on the original machine semantics and compares 468 coordinates using integer polynomials.

The [row degree calculation for finding 107](audit-dec27/degree195/README.md#reproduction-and-scope) checks four Lean reports and all positive monomial degrees over two fields. The [label agreement analysis for finding 15](audit-dec27/tree216/README.md#reproduction-and-scope) checks ten integer comparisons with Lean. The probability argument is written separately.

The [projective-line test for note 203](audit-dec27/regular203/README.md#reproduction-and-scope) checks nine Lean reports and reconstructs all parallel pairs in two finite-field examples.

The [rank-splitting test for note 211](audit-dec27/rank211/README.md#reproduction-and-scope) checks nine Lean reports on the scalar failure probability and the joint probability bound. The latter uses the original probability law and assumes the estimates identified in the proof.

The [local cutting-planes derivation for note 177](audit-dec27/lines177/README.md#reproduction-and-scope) extracts the inference rules from the pinned checkout and checks 24 Lean reports. The [first crossing](audit-dec27/lines177/First.md#reproduction-and-scope) adds four numerical checks.

The [threshold check for finding 91](audit-dec27/locality170/README.md#reproduction-and-scope) and [bisection counts for findings 89 and 90](audit-dec27/second185/README.md#reproduction-and-scope) each compare 15 Lean reports and an independent Python calculation. The [simultaneous probability event for note 202](audit-dec27/listevent202/README.md#reproduction-and-scope) checks five reports against the original coding statements.

The [Frege system comparison for finding 83](audit-dec27/rules171/README.md#reproduction-and-limits) checks 20 axiom reports. A [separate replay](audit-dec27/rules171/Four.md#reproduction-and-limits) checks 12 more for the four-symbol case. The full conversion to a fixed system is a written argument.

The [layout comparison for finding 102](audit-dec27/layout152/README.md#theorem-impact-and-reproduction) replays 16 Lean reports and 22 finite counts, including five independent row enumerations.

The [common-length proof for finding 73](audit-dec27/width160/README.md#reproduction-and-scope) reuses nine earlier QBF proof files with 43 reports and adds two more Lean results.

The [cutoff conversion for finding 101](audit-dec27/cutoff152/README.md#reproduction-and-scope) uses Std and compares 13 Lean reports. The [shared-variable check for finding 104](audit-dec27/shared175/README.md#reproduction-and-limits) extracts the original definitions and compares 22 reports.

The [per-input cost check for finding 103](audit-dec27/unit163/README.md#reproduction) extracts the machine definitions and compares 28 Lean reports for the simulation criterion and four examples.

The [orbit and computability check for finding 100](audit-dec27/guard190/README.md#reproduction-and-scope) combines the group test, orbit split and computability arguments in one Lean input with 26 axiom reports.

The [bit-probe check for finding 99](audit-dec27/probes187/README.md#reproduction-and-limits) compares ten Lean reports and the exact adaptive test results for four finite groups.

The [model and size rechecks for findings 80 and 81](audit-dec27/sizes167/README.md#reproduction) compare three Lean reports and both finite enumerations. The [strongly connected example for finding 84](audit-dec27/classes181/README.md#reproduction) checks all positive lags and all complements in Std.

The [conditioning check for finding 79](audit-dec27/sink168/README.md#reproduction) uses the original law and parameter definitions in four Lean reports. The [common multiplication rule for finding 88](audit-dec27/fixed183/README.md#reproduction) uses five standalone Lean checks.

The [restricted SAT construction for note 163](audit-dec27/dense163/README.md#reproduction) uses Lean 4.34.1 with Std and Python for the independent encoding check. Two further replays use the original definitions to check the occurrence threshold and the shape of the published construction in 27 reports, including the nine Std results.

The [finite-length check for note 202](audit-dec27/rounding202/README.md#reproduction) uses only Lean 4.34.1 and Std. The [note 160 replay](note-160-strict/README.md#reproduction) rechecks 21 modules against the pinned source. The [extension](audit-dec27/strict160/Recheck.md#reproduction) checks the two numbered conclusion types. The [orientation and packing checks](audit-dec27/tight215/README.md#reproduction-and-scope) use Std and Python exact arithmetic.

The [graph cover checks for finding 55](audit-dec27/ring195/README.md#reproduction) include 24 standard library reports and an independent finite-field calculation. The native runner checks [18 additional results](audit-dec27/ring195/native.log) using the upstream polynomial spaces.

The [replay guide](audit-dec27/README.md#reproduction) covers the circuit selection argument and the rerun of findings 16 and 17. The [native circuit check](audit-dec27/circuit187/README.md#reproduction) covers the cutoff equivalence, all target-search capacities, the graph statements, the exact linear budget and three changes to the solver premise in 44 axiom reports for finding 17. For finding 16, the [two clocks](audit-dec27/clock165/README.md#reproduction) use native modules. The [fixed counter](audit-dec27/ripple165/README.md#scope-and-reproduction) has a standalone replay. The [all-exponents replay](audit-dec27/clock165/all.sh) combines both machine conventions and the exact library minimum in 42 reports against the original modules. The [renaming proof for finding 54](audit-dec27/dense192/README.md#reproduction) preserves every selected word. The [width criteria for finding 18](audit-dec27/access162/README.md#evidence-and-reproduction) use the original word machine and the checked introductory computer extraction. The [two-node extension for finding 12](audit-dec27/switching172/README.md#reproduction-and-limits) reuses the pinned definition extracts. Its combined native replay checks the full switching law, size comparison and final encoding safeguard in 36 reports, including eight for the separate precomposition argument. The [matched-input checks for finding 71](audit-dec27/paired174/Review.md#reproduction) compile the pinned CNF definitions directly. A second replay verifies the output gap and tape bound against 56 reports. The [fair-coin sampler for finding 95](audit-dec27/fair184/README.md#reproduction) checks 19 axiom reports, 4,096 patterns of rejecting rows and 18 large parameter examples. The [permutation walk tests](audit-dec27/sign196/README.md#evidence-and-reproduction) compare 21 axiom reports and independently count words and tuple collisions on four to six points. The [coloring check for finding 94](audit-dec27/fibers183/README.md#evidence-and-reproduction) compares 21 axiom reports, three first-fit orders and the exact rate estimates. The [finite-choice check for finding 23](audit-dec27/menu199/Review.md#check-and-limits) compares three Lean inequalities and the diagonal laws on all 278 binary events through three coordinates.

## Final specification review and full Goldreich replay

The [reproduction guide](final-review/README.md) separates the source inventory and selected experiments from the full Note 18 proof replay. The [Linux run](final-review/note18.log) passed all groups, coverage and controls. See the [reported versions and file hashes](final-review/versions.log), [transcript check](final-review/check_replay.py) and [93 decisions](final-review/REGISTER.md).

## Finding 62 and the exact four-fiber cutoff

The [guide](fiber-sums/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Fiber-sums.zip) includes the reports, check script, expected logs and hashes.

## Finding 55 under the original normality requirement

The [guide](normal-chains/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Normal-chains.zip) includes the reports, check script, expected logs and hashes.

## Two graphs that agree through five steps and have different ranks

The [guide](cubic-ranks/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Cubic-ranks.zip) includes the reports, check script, expected logs and hashes.

## Findings 55 and 62 at every trace level

The [guide](trace-81/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Trace-81.zip) includes the reports, check script, expected logs and hashes.

## Note 160 · Strictly alternating QBF with short clauses

The [reproduction guide](note-160-strict/README.md#reproduction) covers the original construction, the pointwise width lower bound and the restricted theorem for three machine models. The [runner](note-160-strict/replay.sh) checks [130 axiom reports](note-160-strict/expected.log) across 21 modules, including nine from the earlier layout study.

## Note 174 · Reading the input and writing a proof

The [guide](note-174-automation/README.md#reproduction) covers the exact head-position and proof-size checks and the automation equivalences. The [runner](note-174-automation/replay.sh) compares [53 axiom reports](note-174-automation/expected.log) across six modules, including one from the earlier encoding checks.

## Note 174 · Formula bits, proof bits and the threshold

The [guide](note-174-bits/README.md#reproduction) covers the original reduction, the normalization, and the bounds on both output representations. The [script](note-174-bits/replay.sh) rebuilds five modules and checks [79 axiom reports](note-174-bits/expected.log).

## Findings 56 and 61 under the original sampler

The [guide](tensor-rank/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Tensor-rank.zip) includes the reports, check script, expected logs and hashes.

## Finding 57 reaches an essential circuit wire

The [guide](circuit-rows/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Circuit-rows.zip) includes the reports, check script, expected logs and hashes.

## Findings 55 and 62 on the original grid matrix

The [guide](grid-covers/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Grid-covers.zip) includes the reports, check script, expected logs and hashes.

## Finding 34 and the dependence of proof depth on the rules

The [guide](frege-depth/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Frege-depth.zip) includes the reports, check script, expected logs and hashes.

## Findings 16 and 19 after repairing the statements

The [guide](verifier-width/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Verifier-width.zip) includes the reports, check script, expected logs and hashes.

## Note 160 · General simulation and the QBF lower bound

The [reproduction guide](note-160-layout/README.md#reproduction) covers the two executable packing rules, the five-instruction program and both stronger QBF results. The [runner](note-160-layout/replay.sh) checks all 16 modules against the [saved transcript](note-160-layout/expected.log).

## A sharp degree change in the pigeonhole proof

The [guide](pigeonhole/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Pigeonhole.zip) includes the reports, check script, expected logs and hashes.

## Extra vertices cannot reduce the optimal parity gadget cost

The [guide](cut-projections/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Cut-projections.zip) includes the reports, check script, expected logs and hashes.

## Finding 58 on actual tree messages

The [guide](tree-messages/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Tree-messages.zip) includes the reports, check script, expected logs and hashes.

## Different graphs, identical optima, and a stronger bisection argument

The [guide](graph-cuts/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Graph-cuts.zip) includes the reports, check script, expected logs and hashes.

## A fixed program with one read per bit, and two checks on clique counting

The [guide](resource-counts/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Resource-counts.zip) includes the reports, check script, expected logs and hashes.

## Note 156 · Minimum oracle circuit costs

The [reproduction guide](note-156/README.md#reproduction) covers seven modules. The [script](note-156/replay.sh) builds them against the pinned circuit and oracle definitions and compares [74 axiom reports](note-156/expected.log).

## When do three bases suffice modulo three?

The [guide](note-213/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Note-213.zip) includes the reports, check script, expected logs and hashes.

## The smaller threshold holds, and a matrix filter can reject an identity

The [guide](levels-and-shifts/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Levels-and-shifts.zip) includes the reports, check script, expected logs and hashes.

## Note 165 · Stronger statements for findings 16 and 19

The [reproduction guide](note-165/README.md#reproduction) uses the original Lean modules for both verifier models and the automaton lower bound. The [runner](note-165/replay.sh) checks the regenerated proofs and the [expected output](note-165/expected.log).

## Five branching edges and one variable matrix entry

The [guide](decision-problems/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Decision-problems.zip) includes the reports, check script, expected logs and hashes.

## Why skipping the scan is insufficient

The [guide](note-192/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Note-192.zip) includes the reports, check script, expected logs and hashes.

## Which changes to a clause affect proof length?

The [guide](note-171/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Note-171.zip) includes the reports, check script, expected logs and hashes.

## How much do the majority and matching proofs establish?

The [guide](formula-matching/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Formula-matching.zip) includes the reports, check script, expected logs and hashes.

## Which choices are fixed in the lower bounds?

The [guide](model-quantifiers/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Model-quantifiers.zip) includes the reports, check script, expected logs and hashes.

## How far are the hard cubes from linear programming?

The [guide](note-168/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Note-168.zip) includes the reports, check script, expected logs and hashes.

## How often is the sorting problem hard?

The [guide](circuit-inputs/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Circuit-inputs.zip) includes the reports, check script, expected logs and hashes.

## Theorem checks for findings 18 and 48

[Replay the RAM and bisection checks](theorem-impact/README.md#reproduction) and compare their expected output.

## What can a proof assume about the path to an optimum?

The [guide](proof-scope/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Proof-scope.zip) includes the reports, check script, expected logs and hashes.

## Findings 47 and 73 on RAMs and quantified formulas

[Reproduce the uniform processor, the separation and the prefix length bound](note-160/README.md#reproduction) from the pinned note 160 sources.

## What do two spare systems guarantee?

The [guide](note-220/README.md#reproduction) covers the written proofs, standalone checks and their limitations. The [evidence archive](Note-220.zip) includes the reports, check script, expected logs and hashes.

## Finding 71 and proof search in note 174

[Replay the three Lean checks](note-174/README.md#reproduction) on the input tape, the size of the selected reduction and the minimum cost of writing a proof.

## Findings 66–68

The [reproduction guide](findings-66-68/README.md#reproduction) lists the standalone checks and the scope of the mathematical arguments. The [archive](Findings-66-68.zip) includes reports, checks, expected logs and checksums.

## Findings 62–65

The [reproduction guide](findings-62-65/README.md#reproduction) lists the standalone checks and the scope of the mathematical arguments. The [archive](Findings-62-65.zip) includes reports, checks, expected logs and checksums.

## Repairs for Goldreich findings 69 and 70

[Run the checker tests and paper build](goldreich-repairs/README.md#reproduction) using the [standalone archive](Goldreich-repairs.zip). The [full upstream procedure](goldreich-repairs/README.md#running-the-full-upstream-check) additionally requires compiled Mathlib at the pinned revision.

## Finding 34 and Theorem 1.2 of note 173

[Replay the four Lean checks](finding-34/README.md#reproduction) on clause multiplicity, variable names and both proof-size bounds. The script reads pinned source files from a local Git checkout.

## Findings 59–61 on OR and partition rank

The [reproduction guide](findings-59-61/README.md#reproduction) covers four standalone Lean checks and four Python checks, including the shorter argument for the OR bound. The [archive](Findings-59-61.zip) includes all reports, sources and expected outputs.

## Goldreich verification and finding 70

[Reproduce the source checks, standalone Lean proof and three checker runs](goldreich-verification/README.md#reproduction) using the [evidence archive](Goldreich-verification.zip). The expected failure in the second run belongs to an arithmetic test project. These commands do not rebuild Note 18.

## Findings 56 and 58 on the actual constructions

The [reproduction guide](findings-56-58/README.md#reproduction) separates the standalone checks, the paper's C and Python program and the longer Lean numerical replay. The [archive](Findings-56-58.zip) includes the written arguments, runners, source files for the audit checks and their expected output.

## Goldreich and findings 56, 58 and 69

[Run the six checks](proof-followups/README.md#reproduction) with a clean checkout of the pinned upstream source. The [archive](Proof-followups.zip) includes the reports, source comparisons, standalone Lean proofs, expected output and a replay script. The script leaves the upstream checkout unchanged.

## Finding 57 and the main theorems of note 177

The [follow-up instructions](finding-57/README.md#reproduction) cover three Python checks and three independent Lean files. The [archive](Finding-57.zip) includes the argument, the first-leaf example and the expected outputs.

## Walks, loop equations and input domains

The [reproduction instructions](model-examples/README.md#reproduction) cover eight standalone Lean files and six Python checks across seven notes. The [archive](Model-examples.zip) includes the reports, sources, logs and checksums.

## Statement comparisons for notes 177, 195, 196, 209, 211 and 216

The [instructions](statement-comparisons/README.md#reproduction) cover eight Python checks and a standalone Lean proof of the counting step for note 177. The [archive](Statement-comparisons.zip) includes the reports, sources, expected logs and checksums.

## Notes 185, 192 and 195

The [reproduction guide](additional-checks/README.md#reproduction) and [archive](Additional-checks.zip) include two standalone Lean files, two Python scripts and all four logs. These examples need only Lean 4.34.1 and Python 3.11 or later.

## Additional mathematical examples

The [instructions](theorem-examples/README.md#reproduce-the-checks) cover five Python checks and five Lean files. Three Lean files are standalone models. Two run with the upstream word RAM interpreter. [Download the complete example set](Theorem-examples.zip).

## Follow-up review

The [follow-up guide](follow-up/README.md) includes both the quick checks and the rebuild used for the standards recount. The [archive](Followup-evidence.zip) contains all scripts, reports and logs. The [72 omitted references](follow-up/omitted.tsv) are also available separately.

## Note 15 · Processor tests

The [reproduction guide](note-015/README.md) lists the checks and prerequisites. With the pinned upstream repository in `source`, run the following commands from this repository’s root.

```sh
(cd note-015 && shasum -a 256 -c SHA256SUMS.txt)
sh note-015/run.sh source
```

The [evidence archive](Note-015-evidence.zip) mirrors the [note-015 directory](note-015/). These checks compile the comparator’s dependencies and replay the reporting behavior. The hardware counts come from published records.

## Note 172, Theorem 10.3

The [report](note-172/Note-172-review.md) separates the proof obligations checked in Lean from the mathematical argument connecting them to the original theorem. The [reproduction guide](note-172/README.md) covers the two Lean files, the independent Python tests and the optional extraction of definitions from upstream. The [archive](Note-172-evidence.zip) contains the same evidence as the [note-172 directory](note-172/). To verify and replay it from the repository root with Lean 4.34.1 and Python 3.11 or newer, run

```sh
(
  set -eu
  cd note-172
  shasum -a 256 -c SHA256SUMS.txt
  lean -j2 -DautoImplicit=false LiftingCheck.lean
  lean -j2 -DautoImplicit=false SizeBounds.lean
  python3 -B slots_test.py
  python3 -B circuit_test.py
)
```

## Main theorem checks for notes 165 and 187

Read the [main theorem review](main-theorems/Main-theorem-review.md) for the findings and [the evidence guide](main-theorems/README.md) for what each check covers. From this repository’s root, use Bash, Python 3 and Lean 4.34.1 via elan. If you already have the pinned source checkout, run only the last command with its path.

```sh
git clone --filter=blob:none --no-checkout https://github.com/anthropics/crypto-notes.git source
git -C source checkout --detach a9d52cd52f439085d5bcb306a8c318cd258878e9
bash main-theorems/replay.sh source
```

The script compares four Lean checks and one Python check with the recorded results. It uses temporary build directories. These checks cover selected definitions and logical consequences. They do not rebuild the full Mathlib projects. The [standalone archive](Main-theorem-checks.zip) includes the same files and its own replay instructions.

## Original specification review

Start with the [original report](Specification-review.md). The remaining sections reproduce its source scan and standards checks.

### Reading the evidence

- `results/coverage.tsv` has one row per note plus tools. File counts include tests and generated files. Blank counts are inapplicable. The last three columns are matching **line numbers** in each paper's Lean README. These are navigation aids. The 143 files containing “not formalized” can refer to anything from a side remark to an omitted theorem. Do not count them as errors.
- `results/map-all.tsv` gives a repository-relative source path and line number for each of the 3,060 theorem entries and 7,808 steps. Only named paper theorems have a separate statement column. A generated step points to the generator site. The source match uses namespace and project information. Lean's elaborator has more information.
- `results/import-review.json` lists unmatched source imports, trust-boundary discrepancies and unreached claim sites. External libraries are excluded from the graph. The two import-closure columns in the coverage table count distinct in-repository modules transitively imported from each set of roots, including the roots. Counts overlap across notes.
- `claim-review.csv` covers the 19 applied lockfiles. “extra” means a name also appeared in the bound list, and “remaining_lock_rows” counts entries left after explicit names and those bounds. A wildcard export can overlap the bounds. The scripts check name and format consistency only. In `logs/types.log`, project code 40 denotes note 4's Rust project. In `logs/links.log`, note 2 uses a separate index format covered by `logs/types.log`.
- `results/standards-locks.tsv` covers 170 standards claim locks. Name matches are by exact printed name. A missing match means the name was absent from this **subset** of compiled modules. Libraries for the second models and references were outside it. The last section of `logs/names.log` is a partial cross-check of the standards table. Only 1,513 of its 4,887 names were resolved as theorems by that automatic check. The two FIPS examples in the review are among the 3,374 outside that match and were checked directly in the source.
- `results/standards.json` gives the table recount. Each per-document tuple gives the document, unique clause count, reproduced theorem count using the original suffix rule, and clauses with mixed coverage and omission rows. The reproduced theorem count inherits the reporting error described in the review.
- `rebuild/built.txt` enumerates the selected modules. `logs/selected.log`, `logs/checkdeps.log` and `logs/general-checks.log` record compilation, dependency inspection and the six regression proofs. Four compiled modules contributed no constants under their own module names.
- Source scanning is heuristic. `results/focus.json` lists the narrow structural checks that fired on the mapped propositions. An empty list gives no guarantee against vacuous or mis-specified theorems. The scripts can regenerate the large raw inventory and the unfiltered keyword candidates, which include deliberate test fixtures.

### Reproduce the static pass

Use Python 3.11 or newer and Git. Start in a fresh copy of this audit repository. The first two commands put the pinned upstream project in `source`. Skip those two commands if that checkout is already present. Retain the included module list for the coverage table. The following commands read the checkout as data. They regenerate evidence files, so work in a copy if preserving the original records matters.

```sh
git clone --filter=blob:none --no-checkout https://github.com/anthropics/crypto-notes.git source
git -C source checkout --detach a9d52cd52f439085d5bcb306a8c318cd258878e9
git -C source rev-parse HEAD
python3 scan.py source results
python3 summarize.py
python3 archives.py source results
python3 mapclaims.py source results
python3 review_specs.py source results
python3 claim-review.py
python3 claim-review-types.py
python3 claim-review-links.py
python3 coverage.py
```

### Reproduce the Lean pass

Lean compilation can execute commands in imported modules. Use an isolated environment with read-only sources, no network, and a writable output directory. The review used a local sandbox with those restrictions. The portable build script does not configure a sandbox. It expects the real Lean 4.34.1 binary at the absolute path in `LEAN_BIN`. Start with a fresh copy of this package, without stale compiled artifacts.

```sh
export LEAN_BIN="$(cd source/notes/000014-standards/lean && elan which lean)"
"$LEAN_BIN" --version
python3 build_selected.py
export LEAN_PATH="$PWD/rebuild"
"$LEAN_BIN" -j1 -DautoImplicit=false SpecChecks.lean
"$LEAN_BIN" -j1 -DautoImplicit=false rebuild/CheckDeps.lean
"$LEAN_BIN" -j1 -DautoImplicit=false rebuild/CheckNames.lean > rebuild/decls.tsv
python3 name_audit.py
```

For the six regression proofs alone, run `python3 build_selected.py focus` in a fresh copy, then run only the command for `SpecChecks.lean` with the same environment. The shorter build omits modules required by `CheckDeps.lean`. The full selection excludes kernel-vector modules and files requiring dependencies outside the two local libraries. The scripts reuse compiled files already in `rebuild`. A full rerun should report 242 built and no failures. The optional `focus` build replaces the list of built files.

These checks apply to the specified revision. The source remains unchanged. The TLS checks demonstrate model behavior. The optional enum restriction in the test namespace illustrates one interpretation of RFC 9846. These proofs do not establish an RFC violation.
