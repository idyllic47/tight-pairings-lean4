"""Exact periodic-orientation decision by branching only on a missing edge of
a hypothetical ordered lift. A matched partial window excludes every completion.
Every assigned triple must be transitive; all order comparisons have period L.
"""
import numpy as np
from numba import njit
from explore_five_block import perfect
from pairing_checks import check

@njit
def visit(bits,L,n,k,counters,limit):
    counters[0]+=1
    if counters[0]>limit:return -1
    d,i=1+k//L,k%L
    # Require transitivity on every fully specified triple ending at distance d.
    for previous in range(max(0,k-1),k):
        dist,start=1+previous//L,previous%L
        v=bits[dist,start]
        if v<0:continue
        for x in range(1,dist):
            a,b=bits[x,start],bits[dist-x,(start+x)%L]
            if a==b and a!=v:return 0
    if i==0 and d>=2:
        for s in range(L):
            adj=np.zeros((2,n),np.int64)
            for j in range(n):
                for x in range(1,min(d,j+1)):
                    a=bits[x,(s+j-x)%L]
                    adj[a,j]|=1<<(j-x)
                    adj[a,j-x]|=1<<j
            for a in range(2):
                if perfect(adj[a],(1<<n)-1):
                    counters[1]+=1
                    return 0
    if d==n:return 1
    for a in range(1 if k==0 else 2):
        bits[d,i]=a
        outcome=visit(bits,L,n,k+1,counters,limit)
        if outcome:return outcome
    bits[d,i]=-1
    return 0

def exact(r,L,cap):
    bits=np.full((2*r,L),-1,np.int64)
    counters=np.zeros(2,np.int64)
    outcome=visit(bits,L,2*r,0,counters,cap)
    if outcome==1:
        # Audit every reported hit using induced finite ranks and both tests.
        for s in range(L):
            w=[sum((bits[abs(i-j),(s+min(i,j))%L]==0)==(j<i)
                   for j in range(2*r) if i!=j) for i in range(2*r)]
            assert not any(check(w))
    return outcome,counters.tolist()

if __name__=='__main__':
    assert __debug__
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--r', type=int, nargs='+', choices=range(8, 11), default=[8, 9, 10])
    parser.add_argument('--period', type=int, nargs='+', choices=range(5, 9), default=[5, 6, 7, 8])
    args = parser.parse_args()
    for r in args.r:
        for period in args.period:
            outcome, counts = exact(r, period, 1500000)
            assert outcome == 0, (r, period, outcome, counts)
            print(r, period, counts, flush=True)
