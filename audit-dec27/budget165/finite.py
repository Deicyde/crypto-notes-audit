"""Independent integer arithmetic and direct execution of the two short programs."""
def star(t):
    d = 0
    while t > 1:
        t = (t-1).bit_length()
        d += 1
    return d


def budget(t, c=4):
    k = star(t)
    return (c*t + k-1)//k


def compare(n, t):
    # The five instructions of the full verifier. No cell after t is read.
    cap = 1 << (2*n.bit_length())
    array = [n, t]
    addr = 1 % cap
    value = array[addr] % cap
    limit = 255 % cap
    answer = int(limit < value)
    return answer


def run_slow(width, cutoff):
    pc = 0
    output = []
    reg = 0
    while pc < min(256, cutoff):
        if pc < 255:
            reg = 1 % (1 << width)
        else:
            output.append(reg)
        pc += 1
    return pc == 256, output


def visible(t, c):
    # n=16, multiplier one. The length operation returns the length modulo 32.
    # The legal certificates form all words of the specified length.
    m = budget(t, c)
    return (t % 32, (19+m) % 32, min(m, 14), 18+m < 32)


for c in range(65):
    assert visible(128, c) == visible(256, c)
print('Equal visible layouts for all 65 constants C from 0 to 64.')
for t in [2, 16, 17, 128, 255, 256, 65536, 65537]:
    print(f't={t} log*={star(t)} budget={budget(t)} output={run_slow(5,budget(t))[1]}')
for t in [2**65536-1, 2**65536, 2**65536+1]:
    assert budget(t) >= 256
assert star(2**65536) == 5 and star(2**65536+1) == 6
for t in range(2, 100001):
    assert (budget(t) >= 256) == (t >= 256)
    assert budget(t) >= 5
print('Checked every deadline 2 through 100000 and both sides of the next tower jump.')
count = accepted = 0
for n in range(2, 65):
    for t in range(n, n*n+1):
        count += 1
        passed = run_slow(n.bit_length(), t) == (True, [1])
        assert passed == (compare(n,t) == 1)
        assert passed == (run_slow(n.bit_length(), budget(t)) == (True,[1]))
        accepted += int(passed)
print(f'{count} legal length and deadline pairs through n=64, {accepted} accepting.')
