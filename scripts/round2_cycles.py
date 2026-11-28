"""Search finite core insertions and cyclic permutations. Every search cost
uses the full perfect-matching question; greedy successes are certificates."""
from itertools import permutations
from random import Random

import numpy as np
from numba import njit
from explore_five_block import avoids, nine_core, attach, seven_core
from general_bounds import wing_signs
from graph import asc, pattern
from periodic_pairing_form import median_rotation
from verify import rectangle_score


@njit
def good(w):
    n = len(w)
    # Fast sufficient certificates on typical random permutations.
    for sign in (1,-1):
        used = np.zeros(n,np.bool_)
        for _ in range(n//2):
            best = n+1
            mate = -1
            pick = -1
            for i in range(n):
                if used[i]:
                    continue
                count = 0
                candidate = -1
                for j in range(n):
                    if not used[j] and (j-i)*(w[j]-w[i])*sign>0:
                        count += 1
                        candidate = j
                        if count>=best:
                            break
                if count<best:
                    pick,mate,best = i,candidate,count
            if mate<0:
                break
            used[pick] = used[mate] = True
        else:
            return True
    p = np.argsort(np.argsort(w))
    return rectangle_score(p)==n or rectangle_score(n-1-p)==n


@njit
def cost(w,r):
    return sum_good(w,r,0,len(w)-2*r+1)


@njit
def sum_good(w,r,start,stop):
    k = 0
    for i in range(start,stop):
        k += good(w[i:i+2*r])
    return k


@njit
def free_insert(w,r):
    n = len(w)
    for i in range(n+1):
        for k in range(n+1):
            x = np.empty(n+1,np.int64)
            x[:i] = w[:i]+(w[:i]>=k)
            x[i] = k
            x[i+1:] = w[i:]+(w[i:]>=k)
            if not (np.all(np.diff(x[:r+1])>0) or np.all(np.diff(x[:r+1])<0)):
                continue
            if not (np.all(np.diff(x[-r-1:])>0) or np.all(np.diff(x[-r-1:])<0)):
                continue
            if not any_good(x,r,max(0,i-2*r+1),min(i+1,n+2-2*r)):
                return x
    return w


@njit
def any_good(w,r,start,stop):
    for i in range(start,stop):
        if good(w[i:i+2*r]):
            return True
    return False


def core_search():
    rng = Random(2708)
    for r in (7,8,9,10,12):
        w = np.array(pattern(seven_core(r) if r==7 else nine_core(r)))
        best = w.copy()
        for step in range(100):
            if step%10==0:
                w = best.copy()
            if step%4==0:
                w = free_insert(w,r)
                if len(w)>len(best):
                    best = w.copy()
            i = rng.randrange(len(w)-1)
            z = w.copy()
            z[w==i],z[w==i+1] = i+1,i
            if all(abs(sum(np.sign(np.diff(end))))==r for end in (z[:r+1],z[-r-1:])) and cost(z,r)==0:
                w = z
        signs = wing_signs(r)
        ext = lambda s: [s*x for x in signs]
        v = attach(best.tolist(),ext(int(np.sign(best[-1]-best[-2]))),
                   ext(int(np.sign(best[1]-best[0]))))
        assert all(avoids(v[t:t+2*r]) for t in range(len(v)-2*r+1))
        print("insertion search",r,len(best),len(v),best.tolist(),flush=True)


def ring_search():
    rng = Random(2709)
    for r in (8,9,10,12,16,20):
        bests = []
        for w in (pattern(nine_core(r)),tuple(rng.sample(range(2*r+4),2*r+4))):
            a = np.array(w)
            def score(x):
                return cost(np.r_[x,x[:2*r-1]],r)
            current = best = score(a)
            for j in range(180):
                b = a.copy()
                x,y = sorted(rng.sample(range(len(b)),2))
                if j%3:
                    b[x],b[y] = a[y],a[x]
                else:
                    b[x:y+1] = a[x:y+1][::-1]
                trial = score(b)
                if trial<=current or rng.random()<np.exp((current-trial)/(1-j/181)):
                    a,current = b,trial
                if trial<best:
                    best = trial
                    if best==0:
                        assert all(avoids(np.r_[b,b][t:t+2*r]) for t in range(len(b)))
                        raise AssertionError(("cyclic avoider",r,b.tolist()))
            bests.append((len(a),int(best)))
        print("ring r,(period,min good)",r,bests,flush=True)


def audit_width():
    # Generate exactly all permutations without a decreasing triple by
    # inserting at the end. Earlier decreasing pairs must end below the insert.
    from graph import insert
    layer = [()]
    for n in range(1,12):
        layer = [insert(p,k) for p in layer for k in range(
            max((y+1 for j,y in enumerate(p) if any(x>y for x in p[:j])),default=0),len(p)+1)]
        if n in (7,9,11):
            assert all(asc(p[:-1]) or asc(p[1:]) for p in layer)
            print("width-two full relevant paths",n,len(layer),flush=True)
    rng = Random(11)
    for r in (6,8,12,20):
        for _ in range(100):
            n = 2*r+1
            which = rng.choices(range(2),k=n)
            vals = rng.sample(range(n),n)
            streams = [iter(sorted(x for x,c in zip(vals,which) if c==i)) for i in (0,1)]
            w = np.array([next(streams[c]) for c in which])
            assert any(rectangle_score(np.array(pattern(v)))==n-1 for v in (w[1:],w[:-1]))
    print("sampled width-two 400")


def short_middle(r,L,base):
    """Positive common drift, arbitrary integer offsets. Pair the outside
    at stride L when the middle has size two or four."""
    def key(t):
        q,i = divmod(t,L)
        return base[i]+L*q,i
    if r>=L:
        start = 0
        chains = [list(range(i,2*r,L)) for i in range(L)]
        odd = [v for v in chains if len(v)%2]
        pairs = []
        for x,y in zip(odd[::2],odd[1::2]):
            if key(x[0])>=key(y[-1]):
                x,y = y,x
            pairs.append((x.pop(0),y.pop()))
        for v in chains:
            pairs.extend(zip(v[::2],v[1::2]))
    else:
        k = L-r
        assert k in (1,2) and 2*r>=L
        # The threshold line is constant; away from this finite range all
        # keys lie on the same side. Scan to the first pair of consecutive highs.
        lo = -(max(abs(x) for x in base)//L+3)*L
        hi = -lo
        high = lambda i: key(i)[0]>=0
        h = next(i for i in range(lo,hi) if high(i) and (k==1 or high(i+1)))
        if k==1:
            m,pairs = h-1,[(h-1,h)]
        elif not high(h-2):
            m,pairs = h-2,[(h-2,h),(h-1,h+1)]
        else:
            m,pairs = h-3,[(h-3,h-2),(h-1,h)]
        q = 2*r-L
        start = m-q
        pairs.extend((i,i+L) for i in range(start,m))
    assert sorted(x for e in pairs for x in e)==list(range(start,start+2*r))
    assert all(i<j and key(i)<key(j) for i,j in pairs)


def shell_audit():
    rng = Random(242)
    tests = 0
    for r in (2,3,4,5,8,12,20):
        for L in range(1,r+3):
            for trial in range(120):
                base = [rng.randrange(-9*L,9*L) for _ in range(L)]
                if trial%3==0:
                    base = [100*x for x in rng.sample(range(L),L)]
                short_middle(r,L,base)
                tests += 1
    print("short middle explicit certificates",tests,flush=True)


def periods():
    rng = Random(201)
    tests = 0
    for r in (3,4,5,8,9,10,12,16,20):
        M = 2*r-1
        for L in range(1,M+1):
            if M%L:
                continue
            examples = permutations(range(L)) if L<=7 else (rng.sample(range(L),L) for _ in range(120))
            for p in examples:
                for s in (1,-1):
                    layers = [0]*L if tests%2 else list(p)
                    def key(t):
                        q,i = divmod(t,L)
                        return (layers[i],s*q*L+5*L*p[i],i)
                    _,pairs = median_rotation(r-1,L,layers,[s]*L,key,M)
                    t = min(min(e) for e in pairs)-1
                    cert = pairs+[(t,t+M)]
                    assert sorted(x for e in cert for x in e)==list(range(t,t+2*r))
                    assert all((key(i)<key(j))==(s>0) for i,j in cert)
                    tests += 1
    print("odd period certificates",tests,flush=True)
    w = [0,5,4,3,2,7,6,1]
    a = np.array([100*w[t%8]+t for t in range(13)])
    counts = [sum(rectangle_score(np.array(pattern(s*a[t:t+6])))==6 for t in range(8)) for s in (1,-1)]
    assert counts[0]==0 and counts[1]>0
    print("one-layer sign counterexample",counts,flush=True)


if __name__=="__main__":
    assert __debug__
    shell_audit()
    periods()
    audit_width()
    core_search()
    ring_search()

