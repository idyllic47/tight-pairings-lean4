"""Memory-bounded full D6 enumeration. Lexicographic ranks index dense byte arrays."""
from math import factorial

import numpy as np
from numba import njit

from graph import directions, pairings, pattern

FACT = np.array([factorial(k) for k in range(13)], dtype=np.int64)
POP = np.array([x.bit_count() for x in range(1 << 12)], dtype=np.uint8)


@njit
def next_perm(p):
    i = len(p)-2
    while i >= 0 and p[i] > p[i+1]:
        i -= 1
    if i < 0:
        return
    j = len(p)-1
    while p[j] < p[i]:
        j -= 1
    p[i], p[j] = p[j], p[i]
    l, h = i+1, len(p)-1
    while l < h:
        p[l], p[h] = p[h], p[l]
        l += 1
        h -= 1


@njit
def deletion_rank(p, skip, start, reverse):
    rank, seen, size = 0, 0, 0
    for i in range(len(p)-1, start-1, -1):
        if i == skip:
            continue
        v = len(p)-1-p[i] if reverse else p[i]
        rank += POP[seen & ((1 << v)-1)] * FACT[size]
        seen |= 1 << v
        size += 1
    return rank


@njit
def asc_table(n):
    table = np.ones(1, dtype=np.uint8)
    for s in range(2, n+1, 2):
        new = np.zeros(FACT[s], dtype=np.uint8)
        p = np.arange(s)
        for u in range(len(new)):
            for j in range(1,s):
                if p[j] > p[0] and table[deletion_rank(p,j,1,False)]:
                    new[u] = 1
                    break
            next_perm(p)
        table = new
    return table


@njit
def unrank(u,n):
    p = np.empty(n, dtype=np.int64)
    avail = (1 << n)-1
    for i in range(n):
        k, u = divmod(u,FACT[n-1-i])
        mask = avail
        for _ in range(k):
            mask &= mask-1
        bit = mask & -mask
        p[i] = POP[bit-1]
        avail ^= bit
    return p


@njit
def successor(p,k):
    # Relabel the new suffix after dropping p[0]. k is already its final rank.
    seen = 1 << k
    rank = 0
    for i in range(len(p)-1,0,-1):
        v = p[i] - int(p[i] > p[0])
        v += int(v >= k)
        rank += POP[seen & ((1 << v)-1)] * FACT[len(p)-i]
        seen |= 1 << v
    return rank


@njit
def analyze(n):
    table = asc_table(n-1)
    size = FACT[n]
    low = np.full(size, 255, dtype=np.uint8)
    high = np.zeros(size, dtype=np.uint8)
    indeg = np.zeros(size, dtype=np.uint8)
    p = np.arange(n)
    bad, edges = 0, 0
    for u in range(size):
        l, h = 0, n
        for j in range(n):
            x = p[j]
            if l <= x and table[deletion_rank(p,j,0,True)]:
                l = x+1
            if x < h and table[deletion_rank(p,j,0,False)]:
                h = x
            if l > h:
                break
        if l <= h:
            bad += h-l+1
            l -= int(l > p[0])
            h -= int(h > p[0])
            low[u], high[u] = l,h
            edges += h-l+1
            for k in range(l,h+1):
                indeg[successor(p,k)] += 1
        next_perm(p)
    queue = np.empty(np.sum(low != 255), dtype=np.int32)
    head, tail = 0, 0
    depth = np.zeros(size, dtype=np.int32)
    for u in range(size):
        if low[u] != 255 and not indeg[u]:
            queue[tail] = u
            tail += 1
    removed = 0
    while head < tail:
        u = queue[head]
        head += 1
        p = unrank(u,n)
        for k in range(low[u], int(high[u])+1):
            v = successor(p,k)
            depth[v] = max(depth[v],depth[u]+1)
            indeg[v] -= 1
            removed += 1
            if indeg[v] == 0 and low[v] != 255:
                queue[tail] = v
                tail += 1
    return bad,edges,removed,depth


def run(n):
    bad,edges,removed,depth = analyze(n)
    print("n,bad,edges,removed,maxdepth", n,bad,edges,removed,depth.max(), flush=True)
    assert removed == edges
    # Recover a longest walk backwards, testing actual full-window patterns.
    from graph import interval
    u = int(depth.argmax())
    a = list(map(int,unrank(u,n)))
    for d in range(int(depth[u])-1,-1,-1):
        tail = sorted(a[:n])
        for k in range(n+1):
            rank = tail[k] if k<n else len(a)
            b = [rank] + [x+int(x>=rank) for x in a]
            pre = np.array(pattern(b[:n]))
            idx = deletion_rank(pre,-1,0,False)
            if depth[idx] != d:
                continue
            lo,hi = interval(tuple(pre))
            if lo <= pattern(b[:n+1])[-1] <= hi:
                a = b
                break
        else:
            raise AssertionError("missing predecessor")
    pairs = list(pairings(tuple(range(n+1))))
    assert sorted(a) == list(range(len(a)))
    assert all(not any(directions(a[i:i+n+1],pairs)) for i in range(len(a)-n))
    print("threshold",len(a)+1,"witness",a, flush=True)


if __name__ == "__main__":
    run(9)
    run(11)
