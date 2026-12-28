"""Check the one-probe argument on reduced models and the actual header margins."""
from itertools import permutations, product


def exhaustive(T, w):
    # Two input words in each block. Both output arrangements are equally likely.
    # A leaf may read any payload bit or even an arbitrary function of all orders.
    choices = list(permutations(range(1 << w), 2))
    bits = T * 2 * w
    order_count = 1 << T
    target = len(choices)**T
    size = target * order_count
    full = (1 << size) - 1
    inputs = [0]*bits
    outputs = [0]*bits
    order_mask = [0]*order_count
    i = 0
    for order in range(order_count):
        for words in product(choices, repeat=T):
            order_mask[order] |= 1 << i
            for block in range(T):
                for slot in range(2):
                    for digit in range(w):
                        p = (2*block+slot)*w+digit
                        if (words[block][slot] >> digit) & 1:
                            inputs[p] |= 1 << i
                        if (words[block][slot ^ ((order>>block)&1)] >> digit) & 1:
                            outputs[p] |= 1 << i
            i += 1
    assert i == size
    probes = inputs + [full ^ x for x in inputs] + [sum(x for j,x in enumerate(order_mask) if (y>>j)&1)
                                                   for y in range(1<<order_count)]
    # A common string chooses one answer tree per output bit. Keep exactly the
    # surviving input sets larger than the target, merging identical sets.
    candidates = {full}
    sizes = []
    for desired in outputs:
        if not candidates:
            break
        new = set()
        for choice in probes:
            correct = full ^ (choice ^ desired)
            for current in candidates:
                intersection = current & correct
                if intersection.bit_count() > target:
                    new.add(intersection)
        candidates = new
        sizes.append(len(new))
    best = max((a.bit_count() for a in candidates), default=target)
    assert best == target
    print("blocks",T,"bits per word",w,"best",best,"of",size,"surviving counts",sizes)


for t,w in [(1,2),(1,3),(2,2),(2,3)]:
    exhaustive(t,w)


def preference(W, w):
    # Upper bound after making the preference at each row deterministic.
    # Use 2^(-1/2) <= 3/4 so the score is integer after scaling by 4^(W*w).
    orders = list(permutations(range(W)))
    def score(choice, lost):
        return sum(3**d * 4**(W*w-d) for pi in orders
                   if (d := W*w-sum((w-int(lost and i==0)) for i in range(W)
                                      if pi[i]==choice[i])) >= 0)
    weights = [(score(c,False), score(c,True)) for c in product(range(W), repeat=W)]
    assert max(a for a,b in weights) == score(range(W),False)
    # In the marked row, not even the correct source earns a match at one bit.
    assert max(b for a,b in weights) == score(range(W),True)
    assert max(b for a,b in weights) * 2**w < 4**(W*w)*(2**w - W*(W-1)//2)
    print("rows",W,"width",w,"preferences",len(weights),"marked maximum below distinctness cutoff")


for W in range(2,6):
    preference(W,18)


def tie_count(W,K):
    from collections import Counter
    from math import comb
    tally = Counter(tuple(sorted(range(W),key=keys.__getitem__))
                    for keys in product(range(K),repeat=W))
    assert sum(tally.values()) == K**W
    for order in permutations(range(W)):
        drops = sum(x>y for x,y in zip(order,order[1:]))
        assert tally[order] == comb(K+W-1-drops,W)
    print("stable orders",len(tally),"max multiplicity",max(tally.values()),"of",K**W)


for W,K in [(2,3),(3,5),(4,8),(5,7)]:
    tie_count(W,K)

# For each q, m=2^(q+2), nu=2^m. Do not materialize payloads.
for q in [16,32,64,128,256,512,1024,4096,16384]:
    m = 1 << (q+2)
    headers = [(a,j) for a in range(1,q//16+1) for j in range(1,q//a-14)]
    assert all(2**(a*(15+j))<=m//4 for a,j in headers)
    assert len(headers) == sum(q//a-15 for a in range(1,q//16+1))
    # The slack in the permutation bound is >= nu/(1024*L*b).
    # At L=2 it is >= 2^m/(512*m), absorbing 2m+2 bits and rounding.
    assert 512*m*(2*m+4) < 2**(4*q) and 4*q < m
    # L <= m^(1/16) < m. Check the uniform weaker margin as well.
    assert 256*m*m*(2*m+4) < 2**(4*q)
    A = q.bit_length()-1
    count = sum(a<A for a,j in headers)
    assert count == sum(q//a-15 for a in range(1,min(A,q//16+1)))
    print("q",q,"valid",len(headers),"headers below a =",A,":",count)
