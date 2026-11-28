"""Five-block lower bound, exact window checks and an unrestricted rank beam.

Run from the repository root with python -B and assertions enabled.
"""
from itertools import permutations
from random import Random

import numpy as np
from numba import njit

from general_bounds import wing_signs
from graph import asc, insert, interval, pattern
from verify import rectangle_score


def core(r):
    """Time runs A B C D E have value order A < D < C < B < E.

    A window meeting A misses E since BCD has size 2r-1. Every C needs
    an A partner for ascent, and A is isolated for descent. The exceptional
    equality at r=5 leaves odd B and D in separate ascending components.
    The terminal increasing runs AB and DE both have size r+1.
    """
    assert r>=5
    gap = 4*r
    return [level*gap+sign*i for level, sign, size in (
        (0, 1, r-2), (3, 1, 3), (2, -1, 2*r-7), (1, 1, 3), (4, 1, r-2)
    ) for i in range(size)]


def seven_core(r):
    """U,A,B,X,C,D,E in time, A<D<C<B<U<X<E in value."""
    assert r>=7
    runs=((r,4,-1),(r-4,0,1),(3,3,1),(2,5,1),
          (2*r-9,2,-1),(3,1,1),(r-2,6,1))
    return [8*r*level+sign*j for size,level,sign in runs for j in range(size)]


def seven_witness(r):
    signs=wing_signs(r)
    return attach(seven_core(r),signs,[-s for s in signs])

def nine_core(r):
    """Symmetric core with a decreasing (r+1)-run at either boundary.

    The middle five groups A,B,C,D,E have lengths r-4,5,2r-11,5,r-4.
    Split B into 3+2 and D into 2+3 to place each exterior run between the
    respective value intervals. Reflection with value complement exchanges
    the two ends. The first u exterior points retained in a window are the
    suffix of the first run. For u>=3 they have at most two upward partners.
    For u<=2 more than |A| points of C require distinct partners from A.
    """
    assert r>=8
    runs=((r,6,-1),(r-4,0,1),(3,5,1),(2,7,1),(2*r-11,4,-1),
          (2,1,1),(3,3,1),(r-4,8,1),(r,2,-1))
    return [8*r*level+sign*j for size,level,sign in runs for j in range(size)]


def nine_witness(r):
    signs=[-s for s in wing_signs(r)]
    return attach(nine_core(r),signs,signs)

def attach(center, right, left):
    # Reading outwards on the left reverses both time and value.
    scale = max(map(abs, center))+1
    suffix = [s*(scale+2*i) for i, s in enumerate(right, 1)]
    prefix = [-s*(scale+2*i+1) for i, s in enumerate(left, 1)]
    return pattern(prefix[::-1]+center+suffix)


def avoids(w):
    p = np.array(pattern(w))
    return min(rectangle_score(p), rectangle_score(len(w)-1-p)) > len(w)


@njit
def perfect(adj, mask):
    if not mask:
        return True
    choices = mask
    fewest = len(adj)+1
    vertex = 0
    partners = 0
    while choices:
        bit = choices & -choices
        i = 0
        while (1 << i) != bit:
            i += 1
        candidates = adj[i] & mask
        count = 0
        v = candidates
        while v and count < fewest:
            v &= v-1
            count += 1
        if count < fewest:
            if count == 0:
                return False
            fewest = count
            vertex = bit
            partners = candidates
        choices ^= bit
    while partners:
        bit = partners & -partners
        if perfect(adj, mask ^ vertex ^ bit):
            return True
        partners ^= bit
    return False


@njit
def bounds(p):
    n = len(p)
    adj = np.zeros((2, n), dtype=np.int64)
    for j in range(n):
        for i in range(j):
            direction = int(p[i] > p[j])
            adj[direction,i] |= 1 << j
            adj[direction,j] |= 1 << i
    low, high = 0, n
    for j, x in enumerate(p):
        mask = ((1 << n)-1) ^ (1 << j)
        if x < high and perfect(adj[0], mask):
            high = x
        if x >= low and perfect(adj[1], mask):
            low = x+1
        if low > high:
            break
    return low, high


def grow(a, k, n):
    tail = sorted(a[-n:])
    v = tail[k] if k < n else len(a)
    return tuple(x+(x >= v) for x in a)+(v,)


def beam(r, width, seed):
    # A complete seed path supplies a feasible endpoint in every layer.
    rng = Random(seed)
    n = 2*r-1
    c = core(r)
    baseline = attach(c, wing_signs(r), [])
    layer = {pattern(c[-n:]): pattern(c)}
    best = pattern(c)
    for step in range(1, 2*r*r+1):
        nxt = {}
        for p, a in layer.items():
            low, high = bounds(np.array(p))
            for k in range(low, high+1):
                state = pattern(insert(p,k)[1:])
                if state not in nxt:
                    nxt[state] = (a,k)
        if not nxt:
            break
        states = list(nxt)
        keys = rng.sample(states, min(width,len(states)))
        layer = {p: grow(*nxt[p], n) for p in keys}
        if len(c)+step <= len(baseline):
            a = pattern(baseline[:len(c)+step])
            layer[pattern(a[-n:])] = a
        best = next(iter(layer.values()))
    # Mirror the extended half around the reverse-complement symmetric core.
    # Rebuild left/right from their individual insertion ranks.
    a = pattern(best)
    right = [pattern(a[i-n:i+1])[-1] for i in range(len(c),len(a))]
    v = pattern(tuple(-x for x in reversed(a)))
    for k in right:
        v = grow(v,k,n)
    assert all(avoids(v[t:t+n+1]) for t in range(len(v)-n))
    return v


def audit():
    assert __debug__
    for r in range(5,21):
        w = attach(core(r),wing_signs(r),wing_signs(r))
        assert len(set(w)) == len(w) == 2*r*r-r-r%2-1
        for i in range(len(w)-2*r+1):
            v = w[i:i+2*r]
            assert avoids(v)
            for stride in range(1,r+1):
                assert len({x<y for x,y in zip(v,v[stride:])})==2
            if r > 10:
                continue
            p = np.array(pattern(v[:-1]))
            lo, hi = bounds(p)
            assert lo <= pattern(v)[-1] <= hi
    print("five-block witnesses verified r=5..20", flush=True)
    for r in range(7,31):
        w=seven_witness(r)
        assert len(set(w))==len(w)==2*r*r-3-r%2
        for i in range(len(w)-2*r+1):
            v=w[i:i+2*r]
            assert avoids(v)
            if r<=10:
                lo,hi=bounds(np.array(pattern(v[:-1])))
                assert lo<=pattern(v)[-1]<=hi
    print("seven-block witnesses verified r=7..30",flush=True)
    for r in range(8,31):
        w=nine_witness(r)
        assert len(set(w))==len(w)==2*r*r+r-5-r%2
        for i in range(len(w)-2*r+1):
            v=w[i:i+2*r]
            assert avoids(v)
            if r<=10:
                lo,hi=bounds(np.array(pattern(v[:-1])))
                assert lo<=pattern(v)[-1]<=hi
    print("nine-block witnesses verified r=8..30",flush=True)
    for r in (3,4,5):
        n = 2*r-1
        edges = 0
        for p in permutations(range(n)):
            lo, hi = bounds(np.array(p))
            a, b = interval(p)
            assert (max(0,hi-lo+1), lo if lo<=hi else 0) == (
                max(0,b-a+1), a if a<=b else 0)
            for k in range(lo,hi+1):
                w = insert(p,k)
                for d in range(1,r+1):
                    signs = {x<y for x,y in zip(w,w[d:])}
                    assert len(signs)==2
                edges += 1
        assert edges == {3:78,4:2632,5:132764}[r]
        print("stride/exposure",r,edges,flush=True)
        asc.cache_clear()
    for r in (7,8,9,10):
        w = beam(r,96,20261127+r)
        print("rank beam",r,len(w),w if len(w)>2*r*r-r-r%2-1 else "",flush=True)


if __name__ == "__main__":
    audit()




