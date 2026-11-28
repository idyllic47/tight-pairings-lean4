"""Exact bounded-width search. Keep the last 2r-1 values and the patience
sorting pile tops for -value (LDS length). Rank-compress their union.
Every gap among these retained values is realizable by a fresh rational.
"""
import argparse
from functools import cache
from math import factorial

import numpy as np
from numba import njit
from dense_graph import deletion_rank
from explore_five_block import bounds
from pairing_checks import check
from graph import insert, pattern
from verify import rectangle_score


@njit
def rectangle_bounds(v, memo):
    lo, hi = 0, len(v)
    for j, x in enumerate(v):
        for rev in (False, True):
            if (rev and x < lo) or (not rev and x >= hi):
                continue
            idx = deletion_rank(v, j, 0, rev)
            if memo[idx] == 0:
                u = np.delete(v, j)
                u = u - (u > x)
                if rev:
                    u = len(u) - 1 - u
                memo[idx] = 1 + int(rectangle_score(u) == len(u))
            if memo[idx] == 2:
                if rev:
                    lo = x + 1
                else:
                    hi = x
        if lo > hi:
            return 1, 0
    return lo, hi


def advance(tops, x, k):
    bumped = tuple(t + (t >= x) for t in tops)
    j = next((i for i, t in enumerate(bumped) if t < x), len(tops))
    if j == k:
        return None
    return bumped[:j] + (x,) + bumped[j+1:]


def width_roots(m, k, w=(), tops=()):
    if len(w) == m:
        yield w, tops
        return
    for x in range(len(w)+1):
        t = advance(tops, x, k)
        if t is not None:
            yield from width_roots(m, k, insert(w, x), t)


def exact(r, k):
    m = 2*r-1
    rect = np.zeros(factorial(m-1), dtype=np.uint8)
    edges = {}
    best = tuple(range(m))
    for w, _ in width_roots(m,k):
        a = np.array(w)
        lo,hi = bounds(a)
        low,high = rectangle_bounds(a,rect)
        assert (lo>hi and low>high) or (lo,hi)==(low,high)
        if lo<=hi:
            edges[w] = (lo,hi)

    @cache
    def longest(w,tops):
        lo,hi = edges.get(pattern(w),(1,0))
        result = ()
        if lo>hi:
            return result
        for x in range(max(max(w),max(tops))+2):
            local = sum(v<x for v in w)
            if not lo<=local<=hi:
                continue
            t = advance(tops,x,k)
            if t is None:
                continue
            suffix = insert(w,x)[1:]
            order = {v:i for i,v in enumerate(sorted(set(suffix+t)))}
            path = (x,)+longest(tuple(order[v] for v in suffix),tuple(order[v] for v in t))
            if len(path)>len(result):
                result = path
        return result

    # Replay gaps in the full order for a globally valid witness.
    for w in edges:
        t = []
        for v in w:
            j = next((j for j,z in enumerate(t) if z<v),len(t))
            t[j:j+1] = [v]
        path = longest(w,tuple(t))
        if m+len(path)<=len(best):
            continue
        a=w
        for gap in path:
            active = sorted(set(a[-m:]+tuple(t)))
            x = active[gap] if gap<len(active) else len(a)
            t = advance(t,x,k)
            a = insert(a,x)
        best = a
    decreasing = []
    for i,x in enumerate(best):
        decreasing.append(1+max((decreasing[j] for j in range(i) if best[j]>x),default=0))
    assert sorted(best)==list(range(len(best))) and max(decreasing)<=k
    assert all(not any(check(best[i:i+m+1])) for i in range(len(best)-m))
    print('width',r,k,'maximum',len(best),'witness',best,flush=True)


if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('r',type=int)
    p.add_argument('k',type=int)
    args=p.parse_args()
    assert 2<=args.r<=6 and args.k>=1
    exact(args.r,args.k)

