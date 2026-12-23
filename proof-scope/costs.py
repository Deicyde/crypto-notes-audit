"""Integer certificates for the powers-of-two comparisons in Costs.md."""
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Both coordinates are in units of 1/S, lower end included and upper included.
S=1<<12
LIMIT=4000
CAP=127
bounds={r:((r**S).bit_length()-1) for r in range(1,CAP+1)}
# If r is a power of two then log2 r is known exactly.
def local(r):
    lo=30*r*r+245*r
    scaled=lo*S+30*r*bounds[r]
    return (scaled,scaled+(0 if not (r & (r-1)) else 30*r))


cost={r:local(r) for r in bounds}


def fixed(L):
    return tuple(min(((L+1)//r+1)*(c[i]+5*L*S)
                     for r,c in cost.items()) for i in (0,1))


def unrestricted():
    # Equal dimension cap and symbol count at exponent t. Empty set at t=-1.
    lo,hi,choice={-1:0},{-1:0},{}
    # Splitting r into two nearly equal steps pays at most one extra 5t.
    assert 60*18*19>5*(LIMIT+1)
    for t in range(LIMIT+2):
        candidates=range(1,min(t+1,36)+1)
        lo[t]=min(cost[r][0]+lo[t-r] for r in candidates)+5*t*S
        large,choice[t]=min((cost[r][1]+hi[t-r],r) for r in candidates)
        hi[t]=large+5*t*S
    return lo,hi,choice


def targets(L):
    # In the multiplicative window bound, the product of the extra factors
    # is between 2 and 2e < 8. Log2 H therefore differs from B by 1..3.
    base=(L*L+5*L+6)//2
    return {'Todd':(L*L*S,)*2,'window':((base+1)*S,(base+3)*S),
            'leading only':(L*L*S//2,)*2}


def beats(new,old):
    if new[1]<old[0]:
        return True
    assert new[0]>old[1], (new,old)
    return False


# For L>=4000 r=25 gives a bound below L^2/2.
def margin(L):
    return 25*L*L-2*(L+26)*(28625+5*L)


def main():
    assert margin(LIMIT)>0 and margin(LIMIT+1)>margin(LIMIT)
    # No excluded fixed r can cross any of the three comparison bounds.
    assert all((30*(CAP+1)+245)*(L+1)*S > max(y for _,y in targets(L).values())
               for L in range(1,LIMIT+1))
    lo,hi,choice=unrestricted()
    transitions={}
    for L in range(1,LIMIT+1):
        values={'fixed':fixed(L),'adaptive':(lo[L+1]-5*S,hi[L+1]-5*S)}
        for method,c in values.items():
            for test,b in targets(L).items():
                changes=transitions.setdefault((method,test),[])
                if beats(c,b) != (len(changes)%2==1):
                    changes.append(L)
    for key,value in transitions.items():
        print(*key, 'changes:', *value)
    assert list(transitions.values())==[
        [1216,1217,1219,1221,1225],[3785,3799,3800],[3788,3791,3793,3799,3803],
        [791],[2253],[2261]]
    t=LIMIT+1
    schedule=[]
    while t>=0:
        r=choice[t]
        schedule.append(r)
        t-=r
    assert t==-1 and sum(schedule)==LIMIT+2
    assert schedule==sorted(schedule,reverse=True)
    print('L=4000 schedule (r, repetitions):',list(Counter(schedule).items()))
    # Independent exact product using ordinary integer powers at this one L.
    shift,rest,t=0,1,LIMIT+1
    for r in schedule:
        shift+=30*r*r+245*r+5*min(LIMIT,t)
        rest*=r**(30*r)
        t-=r
    product_floor=shift+rest.bit_length()-1
    assert (product_floor+1)*S>=lo[LIMIT+1]-5*S
    assert product_floor*S<=hi[LIMIT+1]-5*S
    assert 1399*LIMIT*S<lo[LIMIT+1]-5*S
    assert product_floor<1400*LIMIT
    print('L=4000 witness floor(log2 product) =',product_floor)
    print('Optimal adaptive product lies strictly between d^1399 and d^1400.')
    # Check the paper's displayed comparison at L=4000 as a separate test.
    assert 25**6<=2**28 and LIMIT+1<25*161
    paper=((6*25+49+28)*(5*25)+5*LIMIT)*161
    k=3985
    old=(k+1)*k//2
    assert 4*(1<<k)<=1<<LIMIT and (k+1)*8*(1<<k)<=1<<LIMIT
    assert paper<=1950*LIMIT<1985*LIMIT<=old
    print('Paper witness exponent at most',paper,', recursion comparison exponent at least',old)


if __name__=='__main__':
    main()
