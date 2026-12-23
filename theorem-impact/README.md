# How far do findings 18 and 48 reach?

| Earlier observation | Stronger test | Effect on the theorem |
|---|---|---|
| [18 · Input bits can disappear](162/README.md) | One instruction decides whether the length is exactly two in the introductory RAM model. With the same allowed width, both library layouts fail even with unlimited time. | The simulations widen words and preserve answers in one direction. One extra bit fixes this length test. |
| [48 · Repeated variable names](185/README.md) | In the actual generator, fewer than one in 2⁷⁰⁴ equation occurrences repeats a replacement name or matches any original name. The bound permits repeated original names. | In the general graph, deleting the affected rows’ gadget edges while keeping all vertices and the original threshold would still preserve the gap. The published construction allows repetition. |

These are follow-ups to existing observations. Neither result invalidates the main theorem it tests.

## Reproduction

Run in the audit repository with Git, Bash, Lean 4.34.1 and an upstream checkout at `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

```sh
sh theorem-impact/replay.sh /path/to/crypto-notes
```

The [runner](replay.sh) compares three logs. The [RAM report](162/README.md) distinguishes extracted code from mathematical arguments about growth and space. The [bisection report](185/README.md) explains how the standalone counting checks apply to the upstream probability distribution and graph. The transfer between those definitions and the counting checks was reviewed by hand.
