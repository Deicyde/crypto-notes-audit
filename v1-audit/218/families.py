"""Check doubled affine equations on Boolean vertices using exact integer arithmetic."""
from itertools import product, combinations
from functools import reduce
from operator import or_

if not __debug__:
    raise SystemExit("The checks require assertions")


def support(a):
    return sum((v != 0) << i for i,v in enumerate(a))


def trace(row,p):
    a,b=row
    values=[-b]
    for c in a:
        values += [u+c for u in values]
    return sum(1 << j for j,v in enumerate(values) if (v % p if p else v) == 0)


def witnesses(rows,p):
    n=len(rows[0][0])
    masks=[trace(r,p) for r in rows]
    assert all(support(a) and len(a)==n for a,b in rows)
    assert reduce(or_,(support(a) for a,b in rows)) == (1 << n)-1
    assert reduce(or_,masks)==(1 << (1 << n))-1
    private=[z & ~reduce(or_,masks[:i]+masks[i+1:],0) for i,z in enumerate(masks)]
    assert all(private)
    return private


def both(x,y,n):
    """First block occupies the low n bits."""
    return sum(x << (i << n) for i in range(y.bit_length()) if y >> i & 1)


def verify(rows,p):
    n=len(rows[0][0])
    m=len(rows)
    private=witnesses(rows,p)
    zeros=(0,)*n
    for i,j in product(range(m), repeat=2):
        a,b=rows[i]
        c,f=rows[j]
        joined=[(a+c,b+f)]
        keep=[both(private[i],private[j],n)]
        for k,(e,g) in enumerate(rows):
            if i!=k:
                joined.append((e+zeros,g))
                keep.append(both(private[k],private[j],n))
            if j!=k:
                joined.append((zeros+e,g))
                keep.append(both(private[i],private[k],n))
        assert len(joined)==2*m-1
        actual=witnesses(joined,p)
        assert actual[0]==keep[0]
        assert all(x & y == y for x,y in zip(actual,keep,strict=True))
        if p:
            assert 2*n==2*len(joined)
            for t in range(1,len(joined)+1):
                for part in combinations(joined,t):
                    assert reduce(or_,(support(v) for v,_ in part)).bit_count() >= 2*t
    return m*m


def pairing(n):
    pairs=[(tuple(int(k==i)-int(k==i+1) for k in range(n)),0) for i in range(0,n,2)]
    return pairs+[((1,)*n,len(pairs))]


def exceptions(n,p):
    rows=[(a,b) for a in product(range(p),repeat=n)
          if next((c for c in a if c),None)==1 for b in range(p)]
    masks=[trace(r,p) for r in rows]
    axes=[support(a) for a,_ in rows]
    full=(1 << (1 << n))-1
    for block in combinations(range(len(rows)),(n+1)//2):
        if reduce(or_,(masks[j] for j in block))!=full:
            continue
        if reduce(or_,(axes[j] for j in block))!=(1 << n)-1:
            continue
        if any(reduce(or_,(masks[j] for j in block if j!=i))==full for i in block):
            continue
        yield [rows[i] for i in block]


def main():
    tests=sum(verify(pairing(n),0) for n in range(1,8))
    print(f"Integer pairing in dimensions 1 through 7: {tests} choices of the two marked rows")
    for p,n,num in [(2,3,1),(3,5,136)]:
        covers=list(exceptions(n,p))
        assert len(covers)==num
        tested=sum(verify(rows,p) for rows in covers)
        print(f"F{p}: {num} essential covers in dimension {n}, {tested} doubles in dimension {2*n}")
    joined=[((1,1),0),((1,0),1),((0,1),1)]
    witnesses(joined,0)
    used_at_01=reduce(or_,(support(a) for a,b in joined if a[1]==b),0)
    assert used_at_01==2
    print("At (0,1) the joined family uses only the second coordinate among the equations that hold.")




def spare_check():
    from itertools import combinations_with_replacement
    for m in range(1,5):
        last=(1 << m)-1
        tests=accepted=marks=bad=0
        for columns in combinations_with_replacement(range(1,last+1),2*m-1):
            tests+=1
            common=last
            for part in range(1,last+1):
                credit=sum(1 for c in columns if part & c)
                need=2*part.bit_count()-1
                if credit<need:
                    break
                if credit==need:
                    common &= part
            else:
                assert common
                accepted+=1
                for i in range(m):
                    pivot=1 << i
                    # Left rows stay in place. The right copy of i is identified with i.
                    left=columns
                    right=tuple(((c & ~pivot) << m) | (c & pivot) for c in columns)
                    doubled=left+right
                    universe=last | ((last ^ pivot) << m)
                    group=universe
                    while group:
                        if sum(1 for c in doubled if c & group)<2*group.bit_count():
                            break
                        group=(group-1) & universe
                    assert (group==0)==bool(common & pivot)
                    marks+=group==0
                    bad+=group!=0
        print(f"{m} rows, {tests} support multisets, {accepted} pass the sharp test, {marks} good marks, {bad} bad marks")


if __name__=="__main__":
    main()
    spare_check()
