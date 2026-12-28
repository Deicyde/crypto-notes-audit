"""Exhaust every wire setting in small forests, without assuming unsatisfiability."""
from collections import defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("replay with assertions enabled")

atoms = ("p", "q")
recipes = [(k,) for k in ("0", "1")] + [("~", a) for a in atoms]
recipes += [(k, a, b) for k in ("&", "|", ">") for a in atoms for b in atoms]
roots = list(atoms) + recipes

def apply(op, args):
    if op == "0":
        return False
    if op == "1":
        return True
    if op == "~":
        return not args[0]
    a, b = args
    return {"&": a and b, "|": a or b, ">": (not a) or b}[op]


def forest(original):
    # The two occurrences of the same constant may use different input bits.
    gates, occurrences = [], defaultdict(list)
    def gate(op, *args):
        out = len(gates)+2
        gates.append((op, args, out))
        return out

    def allocate(f, helper):
        if f in atoms:
            w = atoms.index(f)
        else:
            op = f[0]
            a = [allocate(child, helper) for child in f[1:]]
            if op in ("0", "1"):
                w = gate("&", helper, gate("~", helper))
                if op == "1":
                    w = gate("~", w)
            elif op in ("~", "&"):
                w = gate(op, *a)
            else:
                left = gate("~", a[0]) if op == "|" else a[0]
                w = gate("~", gate("&", left, gate("~", a[1])))
        occurrences[f].append(w)
        return w
    outputs = [allocate(f, i) for i, f in enumerate(original)]
    # A representative for every common expression, selected independently.
    reps = [dict(zip(occurrences, picks)) for picks in product(*[set(x) for x in occurrences.values()])]
    return gates, occurrences, outputs, reps

total = checks = bad_copies = clean = models = 0
for original in product(roots, repeat=2):
    gates, occ, outputs, representatives = forest(original)
    good_inputs = set()
    valid_inputs = set()
    for vals in product((False, True), repeat=2+len(gates)):
        total += 1
        gate_bad = False
        for op, args, out in gates:
            y = vals[out]
            a = vals[args[0]]
            if op == "~":
                flaws = (a and y, not a and not y)
            else:
                b = vals[args[1]]
                flaws = (y and not a, y and not b, a and b and not y)
            assert any(flaws) == (y != apply(op, [vals[i] for i in args]))
            gate_bad |= any(flaws)
        root_bad = not all(vals[i] for i in outputs)
        if any(len({vals[i] for i in ids}) > 1 for ids in occ.values()):
            bad_copies += 1
            assert gate_bad
        if not gate_bad:
            clean += 1
            assert vals[:2] not in good_inputs
            good_inputs.add(vals[:2])
            if not root_bad:
                models += 1
                valid_inputs.add(vals[:2])
        for rep in representatives:
            checks += 1
            for f in original:
                # Every selected copy's falsity is one of Lean's root faults.
                assert vals[rep[f]] or gate_bad or root_bad
                if f in atoms:
                    continue
                bits = [vals[rep[c]] for c in f[1:]]
                # Every wrong row of the gate table contributes a separate term.
                for row in product((False, True), repeat=len(bits)):
                    fires = tuple(bits) == row and vals[rep[f]] != apply(f[0], row)
                    assert not fires or gate_bad
    assert len(good_inputs) == 4
    def val(f, data):
        if f in atoms:
            return data[atoms.index(f)]
        return apply(f[0], [val(child, data) for child in f[1:]])
    assert valid_inputs == {z for z in good_inputs if all(val(f, z) for f in original)}
assert 0 < models < clean and bad_copies > 0
print("ordered two-root forests", len(roots)**2)
print("wire assignments", total, "with conflicting copies", bad_copies)
print("assignments times representative choices", checks)
print("all gates valid", clean, "all gates and roots valid", models)
