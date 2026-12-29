# Follow-up on the other 130 paper projects

The [v1.0 investigation log](../v1-audit/README.md) has entries for 74 of 204 paper projects. We checked how the proofs and statements are connected in the other 130. We also investigated a specific claim in 100 of them. The 30 projects marked “Imports only” below have since received [individual reviews of their documentation and proof records](../coverage-30/README.md). Their main claims remain unassessed.

This is a supplement to the [v1.0 report](../REPORT-v1.0.md). The earlier 111 observations keep their original numbering. Each row below describes one project. A check that confirms a claim does not count as a new issue.

## Findings

* **[Note 90 · Grader names](090/Review.md)**. The paper says both graders correctly named every competition submission. The formal count records whether they supplied an answer. Replacing every nonempty name with an invalid label left the generated Lean file byte-for-byte identical. The experiment isolates what the proof checks. It says nothing about how many original answers were correct.
* **[Note 39 · Rounding](039/Review.md)**. Rounding a denominator down before taking its reciprocal allows a larger fraction of errors. A concrete rational value separates the two bounds. The intermediate proof already establishes the tighter bound with the denominator rounded up.
* **[Note 88 · Size](088/Review.md)**. Two layouts both described as 253 GB differ by 70,334,208 bytes. The authors describe the layout change. The rounded figure is consistent with both.
* **[Note 120 · Share sizes](120/Review.md)**. A family of examples separates two conditions for every odd number of parties from five onward. The main theorem uses the wider condition. A sharper remark needs an additional counting result that the authors identify as outside the formal proof.
* **[Note 126 · Auction](126/Review.md)**. For at least two prices, the stated protocol can finish two messages earlier. The resulting upper bound matches the proved lower bound for protocols without an oracle. The proof of the improvement is written, with the arithmetic checked separately in Lean.
* **[Note 198 · Dimension](198/Review.md)**. Reusing the guarantee from the main construction can leave almost a factor of ten between the dimension required and the dimension available in a corollary. The formal proof starts again with different parameters and establishes the needed inequality.

No checked example contradicts a main conclusion under its stated assumptions. This conclusion is limited to the specific implications examined. We did not assess attacks, cryptographic hardness, the security of deployed schemes or the validity of every theorem in these projects.

## What the evidence covers

| Scope | Projects | What was checked |
|---|---:|---|
| Result | 9 | A specific mathematical result or example, with a comparison of the stated conditions and the proof. |
| Correctness | 63 | An honest operation, communication cost or accuracy guarantee. Other claims of the paper remain outside the check. |
| Data | 3 | A reported quantity or a transformation from data to a formal record. |
| Component | 25 | A separate definition, mathematical lemma, interface or example. |
| Imports only | 30 | The registered statement and proof files. We did not identify a separable substantive question within the scope of this review. |

All 130 rows include a [source-level check](Visibility.md). The 1,974 theorem entries can reach their named statements. Of 5,096 supporting registrations, 1,908 occur in files that none of their project’s named proofs import. Examples and separate tests can account for this. The [four synthetic runs](checker/README.md) show how the checker counts a predicate that occurs only in the type of a supporting lemma.

Each linked report gives the source lines, argument, test and limits of the conclusion. The audit uses the same [upstream revision](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/projects.json) as v1.0. It includes AI-assisted source review, small independent calculations and standalone Lean proofs. We did not rebuild all the upstream projects. The project counts cannot be used to estimate an error rate.

## Project index

The last column links to the [import table](projects.tsv). It gives the number of named theorems and supporting steps registered by the source project. It is not a count of proofs repeated here.

| Note | Scope | Check | Theorems / steps |
|---:|---|---|---:|
| 18 | Correctness | [Does “every honest ciphertext” survive the change of representation?](018/Review.md) | [22 / 134](projects.tsv#L2) |
| 19 | Correctness | [Does the conversation really fit the stated number of messages?](019/Review.md) | [21 / 92](projects.tsv#L3) |
| 20 | Correctness | [Does perfect decryption cover all raw coin strings?](020/Review.md) | [14 / 36](projects.tsv#L4) |
| 21 | Correctness | [The two probabilities in Theorem 4.1](021/Review.md) | [41 / 44](projects.tsv#L5) |
| 22 | Correctness | [Does one choice of coins work for all circuits?](022/Review.md) | [6 / 35](projects.tsv#L6) |
| 23 | Correctness | [Rounding the exceptional fraction of keys](023/Review.md) | [37 / 42](projects.tsv#L7) |
| 24 | Correctness | [Does a shared random oracle invalidate the sum of failure rates?](024/Review.md) | [17 / 19](projects.tsv#L8) |
| 25 | Correctness | [Can the full exchange use the same error exponent as the decoder?](025/Review.md) | [10 / 36](projects.tsv#L9) |
| 26 | Correctness | [Do the two abort bounds count the same events?](026/Review.md) | [14 / 59](projects.tsv#L10) |
| 27 | Correctness | [Does the 402 GB implementation also carry the correctness bound?](027/Review.md) | [21 / 46](projects.tsv#L11) |
| 28 | Correctness | [Does agreement include a failed key generation?](028/Review.md) | [6 / 41](projects.tsv#L12) |
| 29 | Correctness | [Simultaneous correctness in the imported construction](029/Review.md) | [13 / 37](projects.tsv#L13) |
| 30 | Correctness | [Two extra wires in the evaluation error bound](030/Review.md) | [6 / 36](projects.tsv#L14) |
| 31 | Correctness | [Reindexing a family with almost-always correct keys](031/Review.md) | [4 / 45](projects.tsv#L15) |
| 32 | Correctness | [What does changing the XOR convention cost in correctness?](032/Review.md) | [18 / 26](projects.tsv#L16) |
| 33 | Correctness | [Can publishing the setup string introduce a second key error?](033/Review.md) | [20 / 27](projects.tsv#L17) |
| 34 | Correctness | [Recovering the bit correctness claim from the longer-message family](034/Review.md) | [5 / 24](projects.tsv#L18) |
| 35 | Imports only | Main claim unassessed | [29 / 48](projects.tsv#L19) |
| 36 | Imports only | Main claim unassessed | [18 / 31](projects.tsv#L20) |
| 37 | Imports only | Main claim unassessed | [13 / 34](projects.tsv#L21) |
| 38 | Correctness | [Which lengths have a correctness guarantee?](038/Review.md) | [7 / 51](projects.tsv#L22) |
| 39 | Correctness | [Rounding changes the key-error allowance](039/Review.md) | [15 / 49](projects.tsv#L23) |
| 40 | Correctness | [Does one good random tape cover every description?](040/Review.md) | [17 / 56](projects.tsv#L24) |
| 41 | Correctness | [Does the parameter shift preserve the key-error rate?](041/Review.md) | [11 / 21](projects.tsv#L25) |
| 42 | Correctness | [One exponent and one family](042/Review.md) | [10 / 39](projects.tsv#L26) |
| 43 | Correctness | [Does the majority estimate include the smallest lengths?](043/Review.md) | [13 / 36](projects.tsv#L27) |
| 44 | Component | [Are the round and word boundaries consistent?](044/Review.md) | [19 / 31](projects.tsv#L28) |
| 45 | Correctness | [Does the compiler preserve zero error exactly?](045/Review.md) | [35 / 50](projects.tsv#L29) |
| 46 | Imports only | Main claim unassessed | [8 / 54](projects.tsv#L30) |
| 47 | Correctness | [Does the finite sampling error fit the agreement bound?](047/Review.md) | [9 / 46](projects.tsv#L31) |
| 48 | Correctness | [Can the published error and message count hold together?](048/Review.md) | [17 / 31](projects.tsv#L32) |
| 49 | Correctness | [Is the decoder allowed to round in either direction?](049/Review.md) | [30 / 9](projects.tsv#L33) |
| 50 | Correctness | [Do the parallel runs suffice for an honest majority?](050/Review.md) | [17 / 49](projects.tsv#L34) |
| 51 | Correctness | [How many samples does the agreement proof use?](051/Review.md) | [11 / 26](projects.tsv#L35) |
| 52 | Imports only | Main claim unassessed | [6 / 79](projects.tsv#L36) |
| 53 | Correctness | [Strict inequalities in perfect decryption](053/Review.md) | [11 / 51](projects.tsv#L37) |
| 54 | Correctness | [Does the correctness claim hold at every leaf at once?](054/Review.md) | [13 / 50](projects.tsv#L38) |
| 55 | Imports only | Main claim unassessed | [8 / 45](projects.tsv#L39) |
| 56 | Correctness | [Can the honest message depend on the generated keys?](056/Review.md) | [8 / 69](projects.tsv#L40) |
| 57 | Correctness | [What bit-recovery guarantee does the encryption corollary supply?](057/Review.md) | [6 / 43](projects.tsv#L41) |
| 58 | Component | [Does the field representation cover the stated degrees?](058/Review.md) | [8 / 39](projects.tsv#L42) |
| 59 | Correctness | [Do the three rational error estimates imply the printed bounds?](059/Review.md) | [14 / 22](projects.tsv#L43) |
| 60 | Imports only | Main claim unassessed | [5 / 26](projects.tsv#L44) |
| 61 | Imports only | Main claim unassessed | [13 / 49](projects.tsv#L45) |
| 62 | Imports only | Main claim unassessed | [20 / 23](projects.tsv#L46) |
| 63 | Imports only | Main claim unassessed | [48 / 36](projects.tsv#L47) |
| 64 | Correctness | [Reusing the same decision for several votes](064/Review.md) | [11 / 43](projects.tsv#L48) |
| 65 | Correctness | [Decryption at the last admissible rank](065/Review.md) | [16 / 47](projects.tsv#L49) |
| 66 | Correctness | [What the rounding guarantee covers](066/Review.md) | [12 / 31](projects.tsv#L50) |
| 67 | Correctness | [Two ranks and an eventual size guarantee](067/Review.md) | [20 / 30](projects.tsv#L51) |
| 68 | Correctness | [The equality case in the rank test](068/Review.md) | [19 / 55](projects.tsv#L52) |
| 69 | Correctness | [What happens when the error count rounds up?](069/Review.md) | [12 / 35](projects.tsv#L53) |
| 70 | Correctness | [One output program must work on every input](070/Review.md) | [11 / 39](projects.tsv#L54) |
| 71 | Correctness | [Repetitions with a common prime and matrix](071/Review.md) | [10 / 33](projects.tsv#L55) |
| 72 | Correctness | [The half-unit in modular rounding](072/Review.md) | [10 / 41](projects.tsv#L56) |
| 73 | Correctness | [Shared draws in the short-key receiver](073/Review.md) | [9 / 39](projects.tsv#L57) |
| 74 | Correctness | [Does converting a description to a gate list cost any accuracy?](074/Review.md) | [25 / 38](projects.tsv#L58) |
| 75 | Correctness | [Which key lengths carry the correctness guarantee?](075/Review.md) | [11 / 37](projects.tsv#L59) |
| 76 | Correctness | [Even numbers of batches in the agreement proof](076/Review.md) | [15 / 57](projects.tsv#L60) |
| 77 | Correctness | [A missed match and an incorrect bit](077/Review.md) | [20 / 39](projects.tsv#L61) |
| 78 | Correctness | [The vote bound with finite random coins](078/Review.md) | [16 / 53](projects.tsv#L62) |
| 79 | Component | [Counting bits in the input record](079/Review.md) | [14 / 34](projects.tsv#L63) |
| 80 | Imports only | Main claim unassessed | [21 / 32](projects.tsv#L64) |
| 81 | Correctness | [Error accounting for the honest parties](081/Review.md) | [14 / 38](projects.tsv#L65) |
| 82 | Correctness | [Three offsets in the paper and four in the transcript](082/Review.md) | [12 / 27](projects.tsv#L66) |
| 83 | Imports only | Main claim unassessed | [18 / 31](projects.tsv#L67) |
| 84 | Component | [Do two missing outputs count as agreement?](084/Review.md) | [14 / 32](projects.tsv#L68) |
| 85 | Component | [Framing two variable-length strings](085/Review.md) | [10 / 39](projects.tsv#L69) |
| 86 | Correctness | [A pointwise example of the agreement condition](086/Review.md) | [8 / 18](projects.tsv#L70) |
| 87 | Correctness | [What the zero-size teaching example counts](087/Review.md) | [11 / 58](projects.tsv#L71) |
| 88 | Data | [Two different public strings both reported as 253 GB](088/Review.md) | [4 / 29](projects.tsv#L72) |
| 89 | Correctness | [Honest decryption and the repetition count](089/Review.md) | [14 / 54](projects.tsv#L73) |
| 90 | Data | [What counts as having named a submission?](090/Review.md) | [34 / 8](projects.tsv#L74) |
| 91 | Data | [Payload per attempt and per exchange](091/Review.md) | [38 / 7](projects.tsv#L75) |
| 92 | Imports only | Main claim unassessed | [12 / 31](projects.tsv#L76) |
| 93 | Imports only | Main claim unassessed | [15 / 53](projects.tsv#L77) |
| 94 | Component | [Padding at the last two positions of a block](094/Review.md) | [20 / 60](projects.tsv#L78) |
| 95 | Imports only | Main claim unassessed | [32 / 15](projects.tsv#L79) |
| 96 | Correctness | [Two ways of sampling the sharing polynomial](096/Review.md) | [24 / 27](projects.tsv#L80) |
| 97 | Imports only | Main claim unassessed | [14 / 21](projects.tsv#L81) |
| 98 | Imports only | Main claim unassessed | [13 / 44](projects.tsv#L82) |
| 99 | Imports only | Main claim unassessed | [11 / 27](projects.tsv#L83) |
| 100 | Imports only | Main claim unassessed | [16 / 38](projects.tsv#L84) |
| 101 | Imports only | Main claim unassessed | [17 / 19](projects.tsv#L85) |
| 102 | Imports only | Main claim unassessed | [8 / 35](projects.tsv#L86) |
| 103 | Correctness | [When do sender and receiver evaluate the same function?](103/Review.md) | [19 / 60](projects.tsv#L87) |
| 104 | Component | [Round numbering and the direction flag](104/Review.md) | [18 / 51](projects.tsv#L88) |
| 105 | Component | [Reversing six updates in two different groups](105/Review.md) | [12 / 35](projects.tsv#L89) |
| 106 | Component | [The initial and final key additions](106/Review.md) | [18 / 50](projects.tsv#L90) |
| 107 | Imports only | Main claim unassessed | [15 / 41](projects.tsv#L91) |
| 108 | Component | [Which components count toward the cubic budget?](108/Review.md) | [22 / 20](projects.tsv#L92) |
| 109 | Component | [Matching the forward direction across two Lean interfaces](109/Review.md) | [12 / 48](projects.tsv#L93) |
| 110 | Component | [Which half comes first after an odd number of rounds?](110/Review.md) | [22 / 45](projects.tsv#L94) |
| 111 | Imports only | Main claim unassessed | [12 / 48](projects.tsv#L95) |
| 112 | Component | [The last word of a rotating window](112/Review.md) | [10 / 42](projects.tsv#L96) |
| 113 | Component | [What the AES example verifies](113/Review.md) | [17 / 16](projects.tsv#L97) |
| 114 | Component | [Does a construction with r rounds have r or r + 1 affine maps?](114/Review.md) | [23 / 33](projects.tsv#L98) |
| 115 | Component | [Which layer of a brickwork circuit runs first?](115/Review.md) | [14 / 51](projects.tsv#L99) |
| 116 | Component | [What a permutation of wire positions means](116/Review.md) | [4 / 42](projects.tsv#L100) |
| 117 | Imports only | Main claim unassessed | [32 / 35](projects.tsv#L101) |
| 118 | Result | [Which measure of share length survives a change of secret?](118/Review.md) | [18 / 26](projects.tsv#L102) |
| 119 | Result | [The billion-bit example with the stated constants](119/Review.md) | [19 / 19](projects.tsv#L103) |
| 120 | Result | [Why the improvement for odd numbers of parties needs an extra result](120/Review.md) | [19 / 37](projects.tsv#L104) |
| 121 | Result | [Can the random bits choose the input position?](121/Review.md) | [8 / 48](projects.tsv#L105) |
| 122 | Result | [From a uniform input to every input](122/Review.md) | [25 / 27](projects.tsv#L106) |
| 123 | Correctness | [Repeating a candidate to make rectangular groups](123/Review.md) | [8 / 31](projects.tsv#L107) |
| 124 | Correctness | [Converting the honest coin error to an expectation](124/Review.md) | [22 / 24](projects.tsv#L108) |
| 125 | Correctness | [A fixed table and a growing input capacity](125/Review.md) | [11 / 27](projects.tsv#L109) |
| 126 | Result | [The counting protocol attains the lower bound](126/Review.md) | [24 / 29](projects.tsv#L110) |
| 127 | Correctness | [Input and output order on a three-point domain](127/Review.md) | [9 / 44](projects.tsv#L111) |
| 128 | Correctness | [Which adjacent outputs can be exchanged?](128/Review.md) | [10 / 52](projects.tsv#L112) |
| 129 | Correctness | [One set of honest coins for every message](129/Review.md) | [2 / 38](projects.tsv#L113) |
| 130 | Imports only | Main claim unassessed | [8 / 34](projects.tsv#L114) |
| 131 | Imports only | Main claim unassessed | [12 / 33](projects.tsv#L115) |
| 132 | Correctness | [What makes a majority correct at every length?](132/Review.md) | [7 / 66](projects.tsv#L116) |
| 133 | Result | [Endpoints in the two parts of Theorem 1.1](133/Review.md) | [23 / 44](projects.tsv#L117) |
| 134 | Component | [Two numerical ranges for the agreement parameter](134/Review.md) | [13 / 32](projects.tsv#L118) |
| 135 | Component | [Seven internal nodes and eight output positions](135/Review.md) | [26 / 25](projects.tsv#L119) |
| 136 | Component | [A growing field size and a pointwise minimum](136/Review.md) | [12 / 34](projects.tsv#L120) |
| 137 | Imports only | Main claim unassessed | [11 / 56](projects.tsv#L121) |
| 138 | Imports only | Main claim unassessed | [14 / 32](projects.tsv#L122) |
| 179 | Component | [The overhead of encoding an empty tuple](179/Review.md) | [8 / 25](projects.tsv#L123) |
| 180 | Component | [Counting oriented sides and recovering the genus](180/Review.md) | [9 / 69](projects.tsv#L124) |
| 182 | Component | [Does the choice of analytic continuation matter?](182/Review.md) | [5 / 68](projects.tsv#L125) |
| 186 | Imports only | Main claim unassessed | [10 / 30](projects.tsv#L126) |
| 188 | Component | [What happens exactly at the limit of the binary format?](188/Review.md) | [5 / 27](projects.tsv#L127) |
| 197 | Result | [When does Theorem 1.1 first cover a source?](197/Review.md) | [7 / 33](projects.tsv#L128) |
| 198 | Result | [Can the proof reuse the same extractor?](198/Review.md) | [16 / 35](projects.tsv#L129) |
| 200 | Imports only | Main claim unassessed | [15 / 11](projects.tsv#L130) |
| 221 | Component | [The second implication in Corollary 8.1](221/Review.md) | [23 / 57](projects.tsv#L131) |

## Reproduction

From this directory in a full audit clone, run the following with the pinned upstream checkout available locally. Use Python 3.11 or newer, elan with Lean 4.34.1, Git and OpenSSL. The upstream checkout must contain the files as well as the pinned commit. The audit clone must include the v1.0 history and the site commit used as the baseline.

```sh
python3 -B verify.py /path/to/crypto-notes --full
```

The [runner](verify.py) checks source links, compares the outputs from the per-project tests against the committed logs, regenerates the [import table](projects.tsv) and repeats the [arithmetic fixture](checker/README.md). The [transcript](verify.log) records the counts. Note 90 runs the pinned CSV transcription program, Note 113 runs a public interoperability example through OpenSSL, and the fixture uses the upstream checker on a small arithmetic project. The standalone Lean files verify the facts stated in those files. They do not check the surrounding written arguments.
