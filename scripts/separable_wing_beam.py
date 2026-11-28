"""Beam of monotone inflations of the singleton record wing; lengths are lower bounds."""
from functools import cache
import numpy as np
from numba import njit
from general_bounds import wing_signs
from pairing_checks import check

@njit
def legal(signs, sizes, orientations, pos, r):
    # Only windows meeting the edited block can change. Compute both matching
    # deficiencies by the join/disjoint-union recurrences for monotone blocks.
    start = np.sum(sizes[:pos])
    total = np.sum(sizes)
    for s in range(max(0,start-2*r+1), min(start+sizes[pos],total-2*r+1)):
        offset = 0
        count = 0
        up = down = 0
        for j in range(len(signs)):
            k = min(offset+sizes[j],s+2*r)-max(offset,s)
            offset += sizes[j]
            if k<=0:
                continue
            a = k%2 if orientations[j]==1 else k
            b = k%2 if orientations[j]==-1 else k
            if signs[j]==1:
                up = max(up-k,a-count,(count+k)%2)
                down += b
            else:
                down = max(down-k,b-count,(count+k)%2)
                up += a
            count += k
            if count==2*r:
                break
        if up==0 or down==0:
            return False
    return True

def run(r, width=10):
    signs = np.array([1]*(2*r-1)+wing_signs(r))
    # The initial monotone run also admits inflation as several blocks.
    sizes = np.ones(len(signs), dtype=np.int64)
    orient = signs.copy()
    def materialize(k,o):
        return tuple(signs[j]*(j+1)*2*r+o[j]*i for j in range(len(k)) for i in range(k[j]))
    verified = cache(check)
    def audit(k,o):
        w=materialize(k,o)
        assert len(set(w))==len(w) and max(k)<r
        assert all(not any(verified(tuple(w[i:i+2*r]))) for i in range(len(w)-2*r+1))
        return len(w)
    baseline=audit(sizes,orient)
    # Different orders let early and late blocks compete for the same slack.
    rng=np.random.default_rng(31003+r)
    best=(sizes,orient)
    for order in (np.arange(len(signs)),rng.permutation(len(signs))):
        beam=[(sizes,orient)]
        for pos in order:
            pool=list(beam)
            for k,o in beam:
                for b in range(2,r):
                    for d in (-1,1):
                        ks,os=k.copy(),o.copy()
                        ks[pos],os[pos]=b,d
                        if legal(signs,ks,os,pos,r):
                            pool.append((ks,os))
            rng.shuffle(pool)
            beam=sorted(pool,key=lambda item: int(item[0].sum()),reverse=True)[:width]
        if beam[0][0].sum()>best[0].sum():
            best=beam[0]
    print(r,baseline,audit(*best),[(i,int(b),int(best[1][i])) for i,b in enumerate(best[0]) if b>1],flush=True)

if __name__=='__main__':
    assert __debug__
    for r in (8,9,10,12):
        run(r)

