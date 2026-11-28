"""Record wings, canonical dual Tutte certificates, and switches on long paths."""
from collections import Counter, defaultdict, deque
from itertools import permutations
from pathlib import Path
import re

import numpy as np
from numba import njit

from graph import asc, insert, interval, pattern
from verify import rectangle_score


def wing_signs(r):
    signs = []
    direction = -1
    for depth in range(r-1, 1, -1):
        signs.extend([direction] * depth)
        signs.extend([-direction, direction] * ((r-depth)//2))
        direction *= -1
    signs.append(direction)
    assert len(signs) == 1+(r-2)*r-(r-1)//2
    return signs


def wings(r):
    signs = [1]*(r-1) + wing_signs(r)
    right = [i*s for i,s in enumerate(signs,1)]
    return [-x for x in reversed(right)] + [0] + right


def five_block_trial(r):
    # Inflate the five central monotone triples in witness5.
    d = r-2
    stride = 100*r*r
    core = [u*stride+s*i for u,s in ((0,1),(3,1),(2,-1),(1,1),(4,1))
            for i in range(d)]
    signs = wing_signs(r)
    left = [3*stride+d+i if s < 0 else -stride-i for i,s in enumerate(signs,1)]
    right = [(stride if s < 0 else 6*stride)+s*i for i,s in enumerate(signs,1)]
    a = left[::-1]+core+right
    assert len(set(a)) == len(a)
    good = []
    for t in range(len(a)-2*r+1):
        p = np.array(pattern(a[t:t+2*r]))
        if min(rectangle_score(p),rectangle_score(2*r-1-p)) == 2*r:
            good.append(t-len(left))
    return good


@njit
def chain(p):
    """Return point masks in one optimal chain. Break ties by loop order."""
    n = len(p)
    masks = np.zeros((n+1, n+1), np.int64)
    best = np.zeros_like(masks)
    prev = np.zeros((n+1, n+1, 2), np.int64)
    for i in range(1, n+1):
        for j in range(1, n+1):
            masks[i,j] = masks[i-1,j] | ((1 << (i-1)) if n-p[i-1] <= j else 0)
            for h in range(i):
                for k in range(j):
                    m = masks[i,j] & ~masks[h,j] & ~masks[i,k]
                    c = 0
                    while m:
                        m &= m-1
                        c += 1
                    score = best[h,k] + c + c%2
                    if score > best[i,j]:
                        best[i,j] = score
                        prev[i,j] = (h,k)
            for h,k in ((i-1,j), (i,j-1)):
                if best[h,k] > best[i,j]:
                    best[i,j] = best[h,k]
                    prev[i,j] = (h,k)
    assert best[n,n] >= n+2
    i = j = n
    parts = []
    while i and j:
        h,k = prev[i,j]
        mask = masks[i,j] & ~masks[h,j] & ~masks[i,k]
        if mask:
            parts.append(mask)
        i,j = h,k
    return parts[::-1]


def signature(p):
    p = np.array(p)
    R, Q = chain(p), chain(len(p)-1-p)
    hits = [(i,j) for i,x in enumerate(R) for j,y in enumerate(Q) if x & y]
    deleted = [len(p)-sum(x.bit_count() for x in C) for C in (R,Q)]
    for d,C in zip(deleted,(R,Q)):
        assert sum(x.bit_count()%2 for x in C) >= d+2
    assert len(hits) >= 2
    row = len({i for i,j in hits}) == 1
    col = len({j for i,j in hits}) == 1
    assert row != col and (deleted[0] < deleted[1] if row else deleted[1] < deleted[0])
    return ('R' if row else 'Q', hits[0][0 if row else 1], len(hits), *deleted)


def record_profile(p):
    def side(q):
        return tuple(sum(1 << i for i,x in enumerate(q) if x == f(q[:i+1]))
                     for f in (min,max))
    return side(p) + side(p[::-1])


def quotient(r,rows,internal,exposure):
    """Project only edges whose endpoints both have predecessors and successors."""
    keys = {}
    for p in internal:
        key = record_profile(p)
        if exposure:
            q = tuple(len(p)-1-x for x in p)
            key += tuple(sum(1 << x for j,x in enumerate(p) if asc(v[:j]+v[j+1:]))
                         for v in (p,q))
        keys[p] = key
    adj,deg = defaultdict(set),Counter()
    for p in internal:
        u = keys[p]
        for v,_ in rows[p]:
            if v in internal:
                w = keys[v]
                if w not in adj[u]:
                    adj[u].add(w)
                    deg[w] += 1
    vertices = set(adj) | set(deg)
    queue = deque(u for u in vertices if not deg[u])
    count = 0
    depth = Counter()
    while queue:
        u = queue.popleft()
        count += 1
        for w in adj.get(u,()):
            depth[w] = max(depth[w],depth[u]+1)
            deg[w] -= 1
            if not deg[w]:
                queue.append(w)
    residual = len(vertices)-count
    print('profile',r,'exposure',exposure,'vertices',len(vertices),'residual',residual,
          'longest',None if residual else max(depth.values(),default=0))


def long_paths(r):
    # Parallel insertion ranks may yield differently labeled edges.
    rows, indeg = defaultdict(list), Counter()
    for p in permutations(range(2*r-1)):
        lo,hi = interval(p)
        for rank in range(lo,hi+1):
            w = insert(p,rank)
            v = pattern(w[1:])
            rows[p].append((v,signature(w)[0]))
            indeg[v] += 1
    internal = rows.keys() & indeg.keys()
    for exposure in (False,True):
        quotient(r,rows,internal,exposure)
    queue = deque(p for p in rows if not indeg[p])
    # Keep min/max switch count for each (path length,last label).
    dp = defaultdict(dict)
    summary = {}
    while queue:
        p = queue.popleft()
        states = dp.pop(p,{})
        for (k,_),(lo,hi) in states.items():
            a,b = summary.get(k,(lo,hi))
            summary[k] = min(a,lo),max(b,hi)
        states[(0,None)] = (0,0)
        for v,label in rows.get(p,()):
            target = dp[v]
            for (k,old),(lo,hi) in states.items():
                delta = int(old is not None and old != label)
                key = (k+1,label)
                a,b = target.get(key,(lo+delta,hi+delta))
                target[key] = min(a,lo+delta),max(b,hi+delta)
            indeg[v] -= 1
            if not indeg[v]:
                queue.append(v)
    assert not any(indeg.values())
    print('D',r,'windows',sum(map(len,rows.values())),
          'length:min-max switches',sorted(summary.items()))


if __name__ == '__main__':
    for r in range(3,21):
        a = wings(r)
        assert len(set(a)) == len(a) == 2*r*r-3*r+3-r%2
        for t in range(len(a)-2*r+1):
            p = np.array(pattern(a[t:t+2*r]))
            assert min(rectangle_score(p), rectangle_score(2*r-1-p)) > 2*r
    print('mirrored family r=3..20, every window passed')
    for r in (5,6,7):
        print('five-block core',r,'good starts relative to core',five_block_trial(r))
    bulge = [0,1,2,7,6,5,4,3,9,8]
    windows = [bulge[s:s+8] for s in range(3)]
    assert [max(w)-min(w) for w in windows] == [7,8,7]
    for w in windows:
        signature(pattern(w))
    src = (Path(__file__).resolve().parents[1] / 'TightPairings' / 'Core.lean').read_text(encoding='utf-8')
    witnesses = {4:[19,0,18,1,2,17,16,15,3,4,12,13,14,11,10,9,8,20,21,22,7,6,23,5,24]}
    for r in (5,6):
        body = re.search(rf'def witness{r}\b.*?#\[([^\]]+)\]',src,re.S)[1]
        witnesses[r] = list(map(int,body.split(',')))
    for r,a in witnesses.items():
        windows = [a[t:t+2*r] for t in range(len(a)-2*r+1)]
        sig = [signature(pattern(w)) for w in windows]
        print('witness',r,'(type,center,leaves,deleted R,deleted Q)',sig)
        spans = [max(w)-min(w) for w in windows]
        peaks = [(i,spans[i-1:i+2]) for i in range(1,len(spans)-1)
                 if spans[i-1]<spans[i]>spans[i+1]]
        print('strict span peaks',peaks)
    for r in (3,4,5):
        long_paths(r)
