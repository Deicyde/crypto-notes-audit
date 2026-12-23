# Which choices are fixed in the lower bounds?

These checks cover Notes 166, 167 and 169 at [a9d52cd](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). All three main lower bounds survive the checks below.

## Note 166 · Starting states and branching

An automaton that can start in several states needs exactly $h$ states to recognize the live words on $h$ lanes. Requiring a single initial state raises the minimum to $h+1$, even with silent transitions, for $h\ge2$. At the smaller size we can recover the entire automaton from the language. In the two-lane case only eight of 1,048,576 machines pass the tests and they differ only by renaming states and adding silent self-loops.

[The proof and a replacement alphabet](Starts.md) also explain when the edge-adding letter is necessary. With a different alphabet the same exponential two-way lower bound holds without that particular letter.

## Note 167 · How to count the input

The [size calculation](Sizes.md) connects the number of equations, total atoms and encoded bits. The smallest binary grid in the calculation has 608 atoms and a 454,700,575-bit table representation. The exponent in the memory bound becomes a ninth root when parametrized by bits in that encoding. The [program review](Programs.md) explains why two disjoint edges defeat a parity shortcut and why the connected grids avoid the problem.

The [orbit argument](Orbit.md) strengthens a step of the lower bound. If $n>0$ face flips move an object, the orbit contains at least $p^{n+1}$ elements, where $p$ is the least prime divisor of the modulus. This is sharp for arbitrarily large $n$. The argument also gives the exact minimum for a fixed subgroup of translations.

## Note 169 · A single proof system for all inputs

[One extra axiom](Frege.md) gives a one-line proof at any chosen large index. This rules out a simultaneous starting point for all systems at exponent 2.017 even when the number of rules stays fixed. The paper allows the starting point to depend on the system. The report separately computes the first whole block passing the final numerical comparison in the proof.

## Reproduction

Run `bash check.sh /path/to/crypto-notes` from this directory with a checkout at the commit above. Alternatively run `bash check.sh` with no argument. That mode downloads the four shared proof-system files and one toolchain declaration from the pinned source using curl. Both modes verify those files against SHA-256 digests before compilation.

Use Python 3.11 or later, Bash, diff, and Lean 4.34.1 through elan. The six logs are checked byte for byte. The two automata proofs use Lean's standard library. The Frege extension compiles against the four upstream modules. Python checks small machines, group actions and encodings with exact arithmetic. The general orbit proof, the padding argument and the applications of the Lean lemmas to the papers are written proofs. These checks do not rebuild the three full upstream projects.
