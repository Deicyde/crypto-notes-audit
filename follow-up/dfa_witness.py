"""Finite cross-check of note 165 for k = states = letters = 1.

This is an independent translation of the relevant predicates. The only possible
start state is 0, and the only total transition function has step(0,0) = 0.
Enumerate both accepting sets for A. Taking B = A witnesses language equality.
"""

from itertools import product


def accepted(entries, *, require_valid_accepting=False):
    if len(entries) < 5 or not all(0 <= x < len(entries) for x in entries):
        return False
    k, states, letters, start, count = entries[:5]
    assert (k, states, letters) == (1, 1, 1)
    if 5 + count > len(entries) or (len(entries) - 5 - count) % 3:
        return False
    ids = entries[5 : 5 + count]
    edges = [entries[i : i + 3] for i in range(5 + count, len(entries), 3)]
    if require_valid_accepting and any(q >= states for q in ids):
        return False
    if start != 0 or any(e != [0, 0, 0] for e in edges):
        return False
    return any(
        all(accept[q] == (q in ids) for q in range(states))
        for accept in product((False, True), repeat=states)
    )


cases = [
    ("valid", [1, 1, 1, 0, 1, 0], True, True),
    ("invalid accepting ID", [1, 1, 1, 0, 1, 1], True, False),
    ("invalid start", [1, 1, 1, 1, 1, 0], False, False),
    ("invalid target", [1, 1, 1, 0, 0, 0, 0, 1], False, False),
    ("incomplete triple", [1, 1, 1, 0, 0, 0, 0], False, False),
]
for label, x, expected, fixed in cases:
    result = (accepted(x), accepted(x, require_valid_accepting=True))
    assert result == (expected, fixed)
    print(label, x, "as written =", result[0], "with ID check =", result[1])
