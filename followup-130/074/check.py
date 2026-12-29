"""Check that pulling back a correctness event through a description map preserves the error bound."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

descriptions = range(3)
tapes = range(4)
cases = 0
for images in product(descriptions, repeat=2):
    for errors in product((0, 1), repeat=12):
        # Each flag already records whether some input gives a wrong output.
        def bad_draws(domain):
            return {r for r in tapes if any(errors[3*r+d] for d in domain)}

        before = bad_draws(descriptions)
        after = bad_draws(images)
        assert after <= before
        if len(before) <= 1:
            assert len(after) <= 1
        cases += 1
print(f"Checked {cases} combinations of description maps and error tables.")
