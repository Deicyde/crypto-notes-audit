"""Count tree nodes for the original graph and string inputs. No solver is run."""
if not __debug__:
    raise RuntimeError("Enable assertions")


def pair(x, y):
    return 1 + x + y


def unary(i):
    return 2*i + 1


def table(n, entry_size):
    # The list ends in nil. Each cons contains the pair of an index and a value.
    size = 1
    for i in range(n):
        size = pair(pair(unary(i), entry_size), size)
    return size


def explicit(n):
    row = table(n, 1)  # false and an empty list each encode to nil
    graph = table(n, row)
    graphs = pair(unary(n), pair(graph, graph))
    strings = pair(unary(n), pair(1, pair(row, row)))
    return graphs, strings


def closed(n):
    return 2*n**3 + 8*n**2 + 8*n + 5, 2*n**2 + 8*n + 7


for i in range(1025):
    assert explicit(i) == closed(i)
print('Both tree sizes agree with the nested tables for n = 0 through 1024')
n = 1024
budget = n ** (n.bit_length()-1)
assert budget == 2**100
for example, size in zip(('graphs', 'strings'), explicit(n)):
    threshold = 2*(size+2*budget+2)
    assert threshold > 2**102
    print(example, 'bits', size, 'time strictly above', threshold)
for c in range(101):
    n = 2**(10*c+2)
    for size in closed(n):
        assert size+n+1 <= (n+2)**5
        assert (size+n+1)**c < n**(n.bit_length()-1)
print('Both families beat the proposed deadline for c = 0 through 100')
