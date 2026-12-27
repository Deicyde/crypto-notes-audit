"""Independent finite checks for Note 158. Python 3.10+, standard library only."""
from itertools import product


def choices(n):
    for w in product(range(n), repeat=2):
        for truth in range(16):
            yield truth, w
    for k in range(3):
        for w in product(range(n), repeat=k):
            yield None, w


def encode(m, gates, out, s):
    width = (m+s+1).bit_length()
    refs = {i: i for i in range(m+2)}
    chunks = []

    def emit(w):
        if w in refs:
            chunks.append("0" + format(refs[w], f"0{width}b"))
            return
        table, args = gates[w-m-2]
        for v in args:
            emit(v)
        refs[w] = len(refs)
        chunks.append("11" + "1"*len(args) + "0" if table is None
                      else "10" + format(table, "04b"))

    emit(out)
    cost = sum(1 if t is not None else max(1, len(args)) for t, args in gates)
    assert len(gates) <= s <= cost
    assert sum(chunk[0] == "0" for chunk in chunks) == 1 + sum(
        len(gates[v-m-2][1])-1 for v in refs if v >= m+2)
    program = "1" + "".join(chunks)
    assert len(program) <= 1 + (s+1)*(1+width) + 6*s
    return "000" + program


def parse(code, m, s):
    """Resolve the evaluation stack syntactically, before seeing an oracle."""
    i = code.index("1") + 1
    stack, result, spent = [], [], 0

    def read(n):
        nonlocal i
        i += n
        if i > len(code):
            raise ValueError("short instruction")
        return int(code[i-n:i], 2)

    while i < len(code):
        if read(1) == 0:
            a = read((m+s+1).bit_length())
            if a >= m+2+len(result):
                raise ValueError("unknown address")
            stack.append(a)
            continue
        if read(1) == 0:
            t, k = read(4), 2
        else:
            t, k = None, 0
            while read(1):
                k += 1
        spent += 1 if k <= 2 else k
        if k > len(stack) or spent > s:
            raise ValueError("invalid gate")
        args = tuple(reversed([stack.pop() for _ in range(k)]))
        stack.append(m+2+len(result))
        result.append((t, args))
    if len(stack) != 1:
        raise ValueError("invalid final stack")
    return result, stack[0]


def run(gates, out, x, oracle):
    wires = [0, 1, x]
    for t, args in gates:
        if t is None:
            # Oracle bits in length then lexicographic order, including empty.
            word = 1
            for a in args:
                word = 2*word + wires[a]
            wires.append((oracle >> (word-1)) & 1)
        else:
            wires.append((t >> (2*wires[args[0]]+wires[args[1]])) & 1)
    return wires[out]


def circuits():
    for out in range(3):
        yield (), out
    for g in choices(3):
        yield (g,), 3
        for h in choices(4):
            yield (g, h), 4
    # Force gate renumbering and sharing, including a genuinely 3-ary query.
    yield ((8, (1, 2)), (6, (1, 2)), (None, (4, 3, 4))), 5


def check_code():
    count = 0
    for gates, out in circuits():
        top = max((len(a) for t, a in gates if t is None), default=0)
        s = sum(1 if len(a) <= 2 else len(a) for _, a in gates)
        program = encode(1, gates, out, s)
        decoded, last = parse(program, 1, s)
        for x, oracle in product(range(2), range(1 << ((1 << (top+1)) - 1))):
            assert run(gates, out, x, oracle) == run(decoded, last, x, oracle)
            count += 1
    print("Circuit descriptions:", sum(1 for _ in circuits()))
    print("Comparisons over inputs and all relevant oracle tables:", count)
    for code in ("000", "1011", "110111", "1111110", "10000000"):
        try:
            parse(code, 1, 1)
        except ValueError:
            continue
        raise AssertionError(code)
    print("Malformed programs rejected: 5")


def length_check():
    lengths = [*range(1024, 4097), 159999, 160000, 160001, 639999, 640000]
    for m in lengths:
        n = 1 << m
        s = n//m
        w = (m+s+1).bit_length()
        assert m+2 <= s and w <= m-9
        assert 1+(s+1)*(1+w)+6*s <= (m-2)*s+m-7 <= m*s-1 <= n-1
        # Lower and upper certificates for the two sides of the sharp cutoff.
        # 20^(4s+1) * B^(s+1) = 20 B * (160000 B)^s.
        B = m+s+2
        assert s >= 2*m*(m+2) and 20*B <= n
        if m <= 160000:
            # (160000 B)/n >= 1+(m+1)/(s+1). Avoid a huge product.
            assert 160000*B >= n + m*(m+1)
            assert n < m*(s+1) and (s//m)*(m+1) >= s+1
        else:
            assert 2*m*160000*B <= (2*m-1)*n
            assert s//(2*m) >= m+2
        if m == 1024:
            assert s == 1 << 1014 and w == 1015
            # 20 > 2^4. Bound bit lengths symbolically, never construct D.
            assert 1014*s+4*(4*s+1) > n-1
            print("m=1024: w=1015, literal chain description exceeds 2^m-1 bits")
    print("Length inequalities checked:", len(lengths))
    print("Cutoff certificates checked at m=159999, 160000, 160001, 639999, 640000")


def check_promises():
    # Two promised questions (forced 0 and 1) and one borderline question.
    completions = ((0, 1, 0), (0, 1, 1))
    consistent_zero = lawful_zero = 0
    for first, second0, second1 in product(range(3), repeat=3):
        branch = (second0, second1)
        fixed = {(o[first], o[branch[o[first]]]) for o in completions}
        changing = {(o[first], p[branch[o[first]]])
                    for o, p in product(completions, repeat=2)}
        assert fixed <= changing
        for a, b in changing:
            used = (a, a if branch[a] == first else b)
            assert used in fixed
        for table in range(16):
            def zero_on(paths):
                return all((table >> (2*a+b)) & 1 == 0 for a, b in paths)
            consistent_zero += zero_on(fixed)
            lawful_zero += zero_on(changing)
    assert consistent_zero > lawful_zero
    print("Two-round trees computing zero with fixed / changing answers:",
          consistent_zero, "/", lawful_zero)


if __name__ == "__main__":
    check_promises()
    check_code()
    length_check()
