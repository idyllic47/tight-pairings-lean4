"""Test periodic linear drift families and the record-extremum lower construction."""
from itertools import permutations
from random import Random

import numpy as np

from graph import pattern
from verify import rectangle_score


def good(a):
    p = np.array(pattern(a))
    return rectangle_score(p) == len(p) or rectangle_score(len(p)-1-p) == len(p)


def hits(base, drift, r):
    period = len(base)
    # Residues identify streams, and translating by a period preserves all ranks.
    a = [period*(base[t%period] + t//period*drift) + t%period
         for t in range(period+2*r-1)]
    return any(good(a[t:t+2*r]) for t in range(period))


def records(r):
    signs = [1]*(2*r-1)
    for j in range(r-1, 0, -1):
        signs.extend([(-1 if (r-j)%2 else 1)]*j)
    return [s*i for i,s in enumerate(signs,1)]


if __name__ == "__main__":
    rng = Random(20261126)
    for r in (7,8,9,10):
        tests = 0
        for l in range(2,7):
            for base in permutations(range(l)):
                for d in (-3,-1,1,3):
                    assert hits(base,d,r), (base,d,r)
                    tests += 1
        for _ in range(4000):
            l = rng.randint(7,4*r)
            base = rng.sample(range(4*l),l)
            d = rng.choice((-l,-3,-1,1,3,l))
            assert hits(base,d,r), (base,d,r)
            tests += 1
        print(r,tests,"drift templates all hit")
    for r in range(2,21):
        a = records(r)
        assert len(a) == 2*r-1+r*(r-1)//2
        assert all(not good(a[t:t+2*r]) for t in range(len(a)-2*r+1))
    print("record construction verified r=2..20")
