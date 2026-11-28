"""Exact rank intervals, full overlap graphs, and independently checked witnesses."""
from collections import defaultdict, deque
from functools import cache
from itertools import permutations


def pairings(xs):
    if not xs:
        yield ()
    for j in range(1, len(xs)):
        for rest in pairings(xs[1:j] + xs[j+1:]):
            yield ((xs[0], xs[j]),) + rest


def directions(a, pairs):
    return (any(all(a[i] < a[j] for i, j in m) for m in pairs),
            any(all(a[i] > a[j] for i, j in m) for m in pairs))


def pattern(a):
    ranks = {x: i for i, x in enumerate(sorted(a))}
    return tuple(ranks[x] for x in a)


@cache
def asc(a):
    """Branch on the partner of the first entry. Input may have gaps."""
    if not a:
        return True
    return any(a[0] < a[j] and asc(a[1:j] + a[j+1:]) for j in range(1, len(a)))


def interval(p):
    """Inclusive interval of avoiding insertion ranks in 0..len(p)."""
    lo, hi = 0, len(p)
    # The prefix is standardized. Complementing values reverses direction.
    q = tuple(len(p) - 1 - x for x in p)
    for j, x in enumerate(p):
        if lo <= x and asc(q[:j] + q[j+1:]):
            lo = x + 1
        if x < hi and asc(p[:j] + p[j+1:]):
            hi = x
        if lo > hi:
            break
    return lo, hi


def insert(p, k):
    return tuple(x + (x >= k) for x in p) + (k,)


def graph(r):
    n = 2*r - 1
    adj, deg = defaultdict(dict), defaultdict(int)
    bad = 0
    for u in permutations(range(n)):
        lo, hi = interval(u)
        for k in range(lo, hi+1):
            bad += 1
            v = pattern(insert(u, k)[1:])
            if v not in adj[u]:
                adj[u][v] = k
                deg[v] += 1
    active = set(adj) | set(deg)
    queue = deque(sorted(v for v in active if not deg[v]))
    depth, prev = defaultdict(int), {}
    count = 0
    while queue:
        u = queue.popleft()
        count += 1
        for v, k in adj.get(u, {}).items():
            if depth[v] < depth[u] + 1:
                depth[v], prev[v] = depth[u] + 1, (u, k)
            deg[v] -= 1
            if not deg[v]:
                queue.append(v)
    assert count == len(active), "cyclic residual: inspect before claiming finiteness"
    v = max(depth, key=depth.get)
    length = depth[v]
    assert all(depth[v] > depth[u] for u,row in adj.items() for v in row)
    steps = []
    while v in prev:
        v, k = prev[v]
        steps.append(k)
    a = list(v)
    for k in reversed(steps):
        tail = sorted(a[-n:])
        rank = tail[k] if k < n else len(a)
        a = [x + (x >= rank) for x in a] + [rank]
    pairs = list(pairings(tuple(range(n+1))))
    assert sorted(a) == list(range(len(a)))
    assert all(not any(directions(a[i:i+n+1], pairs)) for i in range(length))
    print(r, bad, sum(map(len, adj.values())), length, len(a)+1, a, flush=True)
    asc.cache_clear()


if __name__ == "__main__":
    for r in range(2, 6):
        graph(r)


