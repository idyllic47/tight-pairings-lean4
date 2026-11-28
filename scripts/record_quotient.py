"""Audit record/exposure quotient cycles on the full internal overlap graph."""
import numpy as np
from numba import njit

from dense_graph import FACT, analyze, asc_table, deletion_rank, successor, unrank


@njit
def profiles(n, depth, table):
    # Only vertices with predecessors can lie strictly inside a path.
    size = FACT[n]
    keys = np.full(size,-1,np.int64)
    lo = np.zeros(size,np.uint8)
    hi = np.zeros(size,np.uint8)
    for u in range(size):
        if depth[u] == 0:
            continue
        p = unrank(u,n)
        plus = minus = 0
        lower,upper = 0,n
        for j,x in enumerate(p):
            if table[deletion_rank(p,j,0,False)]:
                upper = min(upper,x)
                plus |= 1 << x
            if table[deletion_rank(p,j,0,True)]:
                lower = max(lower,x+1)
                minus |= 1 << x
            if lower > upper:
                break
        if lower > upper:
            continue
        # Pack four masks of n-1 bits and two masks of n bits (62 bits at n=11).
        key = 0
        for reverse in (False,True):
            low = high = p[n-1 if reverse else 0]
            lows = highs = 0
            for i in range(1,n):
                x = p[n-1-i if reverse else i]
                if x < low:
                    low = x
                    lows |= 1 << (i-1)
                if x > high:
                    high = x
                    highs |= 1 << (i-1)
            key = (((key << (n-1)) | lows) << (n-1)) | highs
        keys[u] = (((key << n) | plus) << n) | minus
        lo[u] = lower - int(lower > p[0])
        hi[u] = upper - int(upper > p[0])
    return keys,lo,hi


@njit
def projected_edges(n,states,keys,lo,hi):
    cap = 0
    for u in states:
        cap += int(hi[u])-int(lo[u])+1
    edges = np.empty((cap,2),np.int64)
    count = 0
    for u in states:
        p = unrank(u,n)
        for k in range(lo[u],hi[u]+1):
            v = successor(p,k)
            if keys[v] >= 0:
                edges[count] = (keys[u],keys[v])
                count += 1
    return edges[:count]


@njit
def peel(offsets,targets,indegree):
    queue = np.empty(len(indegree),np.int32)
    depth = np.zeros(len(indegree),np.int32)
    head = tail = 0
    for u in range(len(queue)):
        if not indegree[u]:
            queue[tail] = u
            tail += 1
    while head < tail:
        u = queue[head]
        head += 1
        for j in range(offsets[u],offsets[u+1]):
            v = targets[j]
            depth[v] = max(depth[v],depth[u]+1)
            indegree[v] -= 1
            if not indegree[v]:
                queue[tail] = v
                tail += 1
    return len(queue)-tail,depth.max()


def run(n):
    _,edges,removed,depth = analyze(n)
    assert removed == edges
    keys,lo,hi = profiles(n,depth,asc_table(n-1))
    raw = projected_edges(n,np.flatnonzero(keys>=0),keys,lo,hi)
    for exposure in (False,True):
        data = raw if exposure else raw >> (2*n)
        labels,idx = np.unique(data.reshape(-1),return_inverse=True)
        indices = idx.reshape(-1,2)
        order = indices[:,0].argsort()
        indeg = np.bincount(indices[:,1],minlength=len(labels))
        outdeg = np.bincount(indices[:,0],minlength=len(labels))
        offsets = np.r_[0,outdeg.cumsum()]
        residual,longest = peel(offsets,indices[order,1],indeg)
        print('n',n,'exposure',exposure,'vertices',len(labels),'residual',residual,
              'longest',None if residual else longest,flush=True)
        if n == 9:
            assert (len(labels),residual) == ((14860,0) if exposure else (9308,2258))


if __name__ == '__main__':
    run(9)
    run(11)
