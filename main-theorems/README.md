# Main theorem checks

Read [Main-theorem-review.md](Main-theorem-review.md) first. Use a clean checkout of [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) at revision `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Lean 4.34.1 via elan, Bash and Python 3. From this folder, run the following command with the path to that checkout.

```sh
bash replay.sh /path/to/crypto-notes
```

The script builds in temporary directories, compares generated Lean source and logs with the recorded results, and leaves the checkout unchanged. Each subfolder has instructions and scope notes. These are targeted statement checks. They do not reproduce a full build of the papers.

- [In-memory verifier and width bounds](main_ram/README.md)
- [Library verifier](main_ram/library/README.md)
- [Reduction quantifiers and the distinction between a solver and a procedure](main_reduction/README.md)

Extracts from the upstream repository are supplied under its CC0 option, with a copy of the license.
