"""Polynomial rectangle test via Tutte's theorem; exhaustive independent oracle."""
from itertools import permutations

import numpy as np
from numba import njit

from graph import directions, interval, pairings, pattern


@njit
def rectangle_score(p):
    n = len(p)
    count = np.zeros((n+1, n+1), dtype=np.int64)
    best = np.zeros_like(count)
    for i in range(n):
        count[i+1, n-p[i]] = 1
    for i in range(1, n+1):
        for j in range(1, n+1):
            count[i,j] += count[i-1,j] + count[i,j-1] - count[i-1,j-1]
            best[i,j] = max(best[i-1,j], best[i,j-1])
            for h in range(i):
                for k in range(j):
                    size = count[i,j] - count[h,j] - count[i,k] + count[h,k]
                    best[i,j] = max(best[i,j], best[h,k] + size + size % 2)
    return best[n,n]


if __name__ == "__main__":
    for n in (4, 6, 8):
        pairs = list(pairings(tuple(range(n))))
        bad = 0
        for p in permutations(range(n)):
            values = np.array(p)
            actual = directions(p, pairs)
            assert actual == (rectangle_score(values) == n,
                              rectangle_score(n-1-values) == n)
            lo, hi = interval(pattern(p[:-1]))
            assert (lo <= p[-1] <= hi) == (not any(actual))
            bad += not any(actual)
        print(n, "bad", bad, flush=True)
