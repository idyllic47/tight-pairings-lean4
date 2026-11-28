"""Exact separable window search by backward requirements on an initial core.

For an outer block B, each new window has a unique final prefix of B.
Every requirement d_dir(suffix_t(P+B)) >= h pulls back to either an
unconditional truth, a contradiction, or a requirement on suffix_(t-|B|)(P).
A family of future blocks has a conjunction of such requirements. At fixed
added length only coordinatewise minimal requirements need be retained.
"""
from functools import cache, lru_cache
import argparse
import numpy as np
from pairing_checks import matching
from verify import rectangle_score
from graph import pattern

@cache
def sep(n):
    if n == 0: return ((),)
    if n == 1: return ((0,),)
    return tuple(set(join(a,b,s) for i in range(1,n) for a in sep(i)
                     for b in sep(n-i) for s in (0,1)))

def join(a,b,s):
    if s: return tuple(x+len(b) for x in a)+tuple(b)
    return tuple(a)+tuple(x+len(a) for x in b)

@cache
def deficiencies(p):
    a=np.array(p,dtype=np.int64)
    n=len(a)
    out=[]
    for v in (a,n-1-a):
        d=int(rectangle_score(v))-n
        assert d==n-2*matching(v,1)
        out.append(d)
    return tuple(out)

def audit(w,r):
    for i in range(len(w)-2*r+1):
        assert min(deficiencies(pattern(w[i:i+2*r])))>=2

def has_cotree(values, r, one_sided):
    """Independently recover interval cuts from the actual permutation values."""
    @cache
    def visit(lo, hi):
        if hi-lo<=1:
            return True
        for cut in range(lo+1, hi):
            if one_sided and hi-cut>=r:
                continue
            left=values[lo:cut]
            right=values[cut:hi]
            if max(left)<min(right) or max(right)<min(left):
                if one_sided and visit(lo,cut) and all_separable(right):
                    return True
                if not one_sided and visit(lo,cut) and visit(cut,hi):
                    return True
        return False

    @cache
    def all_separable(block):
        if len(block)<=1:
            return True
        for cut in range(1,len(block)):
            left,right=block[:cut],block[cut:]
            if (max(left)<min(right) or max(right)<min(left)) and all_separable(left) and all_separable(right):
                return True
        return False

    return visit(0,len(values))

def block_data(r):
    out={}
    for size in range(1,r):
        for b in sep(size):
            pref=tuple(deficiencies(pattern(b[:i])) for i in range(1,size+1))
            suff=tuple(deficiencies(pattern(b[-i:])) for i in range(1,size+1))
            for s in (0,1):
                out.setdefault((s,pref,suff),b)
    return out

def pull(h,j,d,k,db,sign):
    # j old vertices, k new; h positive and same parity as j+k.
    if d!=sign: return max(0,h-db)
    if max(db-j,(j+k)%2)>=h: return 0
    return h+k

def backward(r):
    n=2*r
    blocks=block_data(r)
    empty=bytes(2*(n-1))
    layers=[[empty]]
    plans={ (0,empty):() }
    for length in range(1,10000):
        results={}
        for (s,pref,suff),b in blocks.items():
            k=len(b)
            if k>length: continue
            for later in layers[length-k]:
                req=bytearray(len(empty))
                valid=True
                for t in range(1,n):
                    for d in (0,1):
                        h=later[2*(t-1)+d]
                        if t<=k:
                            if h>suff[t-1][d]: valid=False;break
                        elif h:
                            need=pull(h,t-k,d,k,pref[-1][d],s)
                            if need>t-k: valid=False;break
                            req[2*(t-k-1)+d]=need
                    if not valid: break
                if not valid: continue
                for i,ds in enumerate(pref,1):
                    j=n-i
                    for d in (0,1):
                        need=pull(2,j,d,i,ds[d],s)
                        if need>j: valid=False;break
                        pos=2*(j-1)+d
                        req[pos]=max(req[pos],need)
                    if not valid:break
                if valid:
                    req=bytes(req)
                    if req not in results:
                        results[req]=((s,b),)+plans[length-k,later]
        # Comparison of positive odd bounds with the universal parity bound.
        # Discard subsumed vectors for this length.
        frontier=[]
        if results:
            keys=sorted(results,key=sum)
            mat=np.empty((len(keys),len(empty)),dtype=np.uint8)
            for key in keys:
                vec=np.frombuffer(key,np.uint8)
                if frontier and np.any(np.all(mat[:len(frontier)]<=vec,axis=1)): continue
                mat[len(frontier)]=vec
                frontier.append(key)
                plans[length,key]=results[key]
        layers.append(frontier)
        if length>=r-1 and all(not row for row in layers[-(r-1):]): break
    else: raise RuntimeError('search cap reached')
    return layers,plans

def meets(a,req):
    return all(h<=ds for i in range(1,len(a)+1)
               for d,ds in enumerate(deficiencies(pattern(a[-i:]))) for h in [req[2*(i-1)+d]])

def materialize(a,plan):
    for s,b in plan: a=join(a,b,s)
    return a

def exact(r):
    n=2*r
    layers,plans=backward(r)
    maximum=max(i for i,x in enumerate(layers) if x)
    # Starting from n-1 identical-direction singletons gives a realizable lower bound.
    # The backward upper bound even permits arbitrary initial suffix deficiencies.
    best=0
    for m in range(maximum,-1,-1):
        a=tuple(range(n-1))
        req=next((req for req in layers[m] if meets(a,req)),None)
        if req is not None:
            w=materialize(a,plans[m,req])
            audit(w,r)
            best=len(w)
            break
    print('one-sided r,lower,upper,frontier sizes',r,best,n+r-3+maximum,[len(x) for x in layers],flush=True)
    return layers,plans


def finite_search(r,layers,plans,one,upper):
    n=2*r
    data=block_data(r)
    empty=bytes(2*(n-1))

    @lru_cache(maxsize=40000)
    def reduce_right(m,left,right,key):
        s,pref,suff=key
        k=len(pref)
        j=m-k
        if j<1:return None
        L=bytearray(left)
        R=bytearray(len(empty))
        if j<n:
            # Only lengths through j are defined on the child.
            L[2*j:]=bytes(len(L)-2*j)
        for t in range(1,min(m,n-1)+1):
            for d in (0,1):
                h=right[2*(t-1)+d]
                if not h:continue
                if t<=k:
                    if suff[t-1][d]<h:return None
                else:
                    need=pull(h,t-k,d,k,pref[-1][d],s)
                    if need>t-k:return None
                    pos=2*(t-k-1)+d
                    R[pos]=max(R[pos],need)
        # Prefix demands that crossed the cut now apply to the full child.
        if j<n:
            for i in range(1,min(k,n-1-j)+1):
                for d in (0,1):
                    h=left[2*(j+i-1)+d]
                    if h:
                        pos=2*(j-1)+d
                        need=pull(h,j,d,i,pref[i-1][d],s)
                        if need>j:return None
                        R[pos]=max(R[pos],need)
        for i in range(1,k+1):
            t=n-i
            if t>j:continue
            for d in (0,1):
                need=pull(2,t,d,i,pref[i-1][d],s)
                if need>t:return None
                pos=2*(t-1)+d
                R[pos]=max(R[pos],need)
        return bytes(L),bytes(R)

    def rev(q):
        return bytes(a for i in range(0,len(q),2) for a in (q[i+1],q[i]))

    def compatible(m,left,right):
        # A vertex deletion changes matching deficiency by at most one.
        # For two intervals I,J, bound both deficits through their intersection:
        # d_up(I)+d_down(J) <= |union| + (|intersection| mod 2).
        up=[]
        down=[]
        for t in range(1,min(n-1,m)+1):
            for start,profile in ((0,left),(m-t,right)):
                for d,entries in enumerate((up,down)):
                    h=profile[2*(t-1)+d]
                    if h>t:return False
                    if h>t%2:entries.append((start,start+t,h))
        for a,b,x in up:
            for c,d,y in down:
                inter=max(0,min(b,d)-max(a,c))
                if x+y>(b-a)+(d-c)-inter+(inter%2):return False
        return True

    @cache
    def solve(m,left,right):
        if not compatible(m,left,right):return None
        if m==1:return (0,) if max(left+right)<=1 else None
        # Both profiles refer to original time; reversal swaps matching directions.

        for flip in ((False,) if one else (False,True)):
            ll,rr=(rev(right),rev(left)) if flip else (left,right)
            for key,b in data.items():
                if len(b)>=m:continue
                child=reduce_right(m,ll,rr,key)
                if child is None:continue
                a=solve(m-len(b),*child)
                if a is not None:
                    w=join(a,b,key[0])
                    return w[::-1] if flip else w
        return None


    def find(total):
        for m in range(n-1,min(total,n+r-3)+1):
            for l in range(1 if one else total-m+1):
                t=total-m-l
                if max(l,t)>=len(layers):continue
                for a in layers[l]:
                    left=rev(a)
                    for b in layers[t]:
                        c=solve(m,left,b)
                        if c is None:continue
                        w=materialize(c[::-1],plans[l,a])[::-1]
                        w=materialize(w,plans[t,b])
                        assert len(w)==total
                        audit(w,r)
                        assert has_cotree(tuple(w),r,one)
                        return w
        return None

    # Every prefix of an avoiding permutation in either class lies in that class.
    # A first core reaching n-1 has length at most n+r-3. Later wings extend
    # independently because a window hitting both wings would contain n+1 points.
    # For each length the backward antichain covers all legal wing extensions.
    lo,hi=n-2,upper+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if find(mid) is not None:lo=mid
        else:hi=mid
    w=find(lo)
    assert w is not None
    print('exact', 'one' if one else 'full',r,lo,w,flush=True)
    return lo
if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('r', type=int, nargs='+', choices=range(2, 8))
    args=p.parse_args()
    for r in args.r:
        layers,plans=exact(r)
        m=max(i for i,x in enumerate(layers) if x)
        finite_search(r,layers,plans,True,3*r-3+m)
        finite_search(r,layers,plans,False,3*r-3+2*m)


