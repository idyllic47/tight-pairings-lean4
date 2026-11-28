"""Restricted backward search with dominance pruning and three monotone initial blocks."""
import numpy as np
from numba import njit
from separable_exact import join, deficiencies, materialize, audit, has_cotree
from graph import pattern

def catalog(r):
    result={}
    for k in range(1,r):
        for pivot in range(k):
            inc=tuple(range(pivot,k))+tuple(range(pivot))
            for b in (inc,inc[::-1]):
                pref=tuple(deficiencies(pattern(b[:i])) for i in range(1,k+1))
                suff=tuple(deficiencies(pattern(b[-i:])) for i in range(1,k+1))
                for s in (0,1):
                    result.setdefault((s,pref,suff),b)
    return [(s,b,np.array(p),np.array(q)) for (s,p,q),b in result.items()]

@njit
def extend(r,req,s,pref,suff):
    n=2*r
    k=len(pref)
    out=np.zeros((n-1,2),np.uint8)
    for t in range(1,n):
        for d in range(2):
            h=req[t-1,d]
            if t<=k:
                if h>suff[t-1,d]:
                    return out,False
            elif h>t%2:
                j=t-k
                need=max(0,h-pref[-1,d]) if d!=s else (0 if pref[-1,d]-j>=h else h+k)
                if need>j:
                    return out,False
                if need>j%2:
                    out[j-1,d]=need
    for i in range(1,k+1):
        j=n-i
        for d in range(2):
            need=max(0,2-pref[i-1,d]) if d!=s else i+2
            if need>j:
                return out,False
            if need>j%2:
                out[j-1,d]=max(out[j-1,d],need)
    return out,True

def run(r,width=24):
    n=2*r
    blocks=catalog(r)
    # Any initial core here is itself a legal one-sided wing. A monotone
    # initial run can be realized entirely by singleton record additions.
    cores={}
    def add(core):
        ds=bytes(x for t in range(1,n) for x in deficiencies(pattern(core[-t:])))
        cores.setdefault(ds,core)
    for i in range(1,n):
        for j in range(r):
            k=n-1-i-j
            if not 0<=k<r:
                continue
            for s in range(4):
                for o in range(4):
                    core=tuple(range(i))
                    for h,bit in ((j,0),(k,1)):
                        b=tuple(range(h))
                        core=join(core,b[::-1] if (o>>bit)&1 else b,(s>>bit)&1)
                    add(core)
    core_profiles=np.array([list(z) for z in cores],dtype=np.uint8)
    core_list=list(cores.values())
    layers=[[(np.zeros((n-1,2),np.uint8),())]]
    best=()
    best_plan=()
    rng=np.random.default_rng(7341+r)
    for length in range(1,4*r*r+1):
        candidates={}
        for s,b,p,q in blocks:
            if len(b)>length:
                continue
            for req,tail in layers[length-len(b)]:
                vec,ok=extend(r,req,s,p,q)
                if ok:
                    key=vec.tobytes()
                    if key not in candidates:
                        candidates[key]=(vec,((s,b),)+tail)
        ordered=sorted(candidates.values(),key=lambda pair:(pair[0].sum(),rng.random()))
        retained=[]
        rows=np.empty((width,2*(n-1)),np.uint8)
        for vec,plan in ordered:
            flat=vec.ravel()
            if np.any(np.all(rows[:len(retained)]<=flat,axis=1)):
                continue
            rows[len(retained)]=flat
            retained.append((vec,plan))
            if len(retained)==width:
                break
        layers.append(retained)
        for vec,plan in retained:
            hits=np.flatnonzero(np.all(core_profiles>=vec.ravel(),axis=1))
            if len(hits):
                best=materialize(core_list[hits[0]],plan)
                best_plan=plan
                break
        if length>=r and not any(layers[-r+1:]):
            break
    assert best and len(set(best))==len(best) and has_cotree(best,r,True)
    audit(best,r)
    # Following the initial core, U can be shifted by an arbitrary constant
    # without changing differences between endpoint potentials.
    u=0
    endpoints=[]
    for sign,b in best_plan:
        direction=1-2*sign
        charge=max(deficiencies(pattern(b[t:]))[sign] for t in range(len(b)))-1
        endpoints.append(u+direction*len(b))
        u+=direction*(len(b)-charge)
    print('late V range on witness',r,max(endpoints)-min(endpoints),flush=True)
    print('backward wing',r,len(best),'last nonempty layer',
          max(i for i,row in enumerate(layers) if row),flush=True)
    return best

if __name__=='__main__':
    assert __debug__
    for r in (8,9,10,12):
        run(r)

