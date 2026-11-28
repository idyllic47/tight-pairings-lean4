"""Sparse enumeration of the full internal overlap graph, with exact parity tables.

Let T_n contain the rank permutations with NO matching of floor(n/2)
ascending pairs. For a fixed tail q, a new first entry of rank k can be
matched to old y>=k precisely when q minus y is outside T_{n-2}. On odd
lengths the new first vertex may also be left unmatched. This makes the
admissible k for failure a suffix of 0..n-1, or empty. Its lexicographic
ranks all have the form k*(n-1)!+rank(q).
"""
from math import factorial
from time import monotonic
import argparse

import numpy as np
from numba import njit
from dense_graph import next_perm
from explore_five_block import avoids, grow
from graph import pattern

FACT=np.array([factorial(i) for i in range(16)],dtype=np.int64)
POP=np.array([x.bit_count() for x in range(1<<15)],dtype=np.int64)
BIT_REVERSE=np.array([int(f"{i:08b}"[::-1],2) for i in range(256)],dtype=np.uint8)


@njit
def has(bits,rank):
    return (bits[rank>>3]>>(rank&7))&1


@njit
def decode(rank,n,p):
    available=(1<<n)-1
    for i in range(n):
        k,rank=divmod(rank,FACT[n-i-1])
        mask=available
        for _ in range(k):
            mask &= mask-1
        bit=mask & -mask
        p[i]=POP[bit-1]
        available ^= bit


@njit
def deletion(p,skip):
    rank=0
    seen=0
    size=0
    for i in range(len(p)-1,-1,-1):
        if i!=skip:
            v=p[i]
            rank+=POP[seen&((1<<v)-1)]*FACT[size]
            seen|=1<<v
            size+=1
    return rank


@njit
def failure_table(n,small,prior):
    rows=FACT[n-1]
    bits=np.zeros((FACT[n]+7)//8,dtype=np.uint8)
    p=np.arange(n-1,dtype=np.int64)
    inverse=np.empty_like(p)
    count=0
    for u in range(rows):
        if n%2==0 or has(prior,u):
            if n%2:
                decode(u,n-1,p)
            for i in range(n-1):
                inverse[p[i]]=i
            for k in range(n-1,-1,-1):
                rank=k*rows+u
                bits[rank>>3] |= 1<<(rank&7)
                count+=1
                if k>0 and not has(small,deletion(p,inverse[k-1])):
                    break
        if n%2==0 and u+1<rows:
            next_perm(p)
    return bits,count


@njit
def pack(bits):
    # Consecutive chunks of eight bytes; prefix has one sentinel.
    blocks=(len(bits)+7)//8
    offsets=np.zeros(blocks+1,dtype=np.uint32)
    for b in range(blocks):
        count=0
        for j in range(8*b,min(8*b+8,len(bits))):
            count+=POP[bits[j]]
        total=int(offsets[b])+count
        assert total<2**32
        offsets[b+1]=total
    return offsets


@njit
def compact(bits,offsets,u):
    b=u>>6
    index=int(offsets[b])
    for j in range(8*b,u>>3):
        index+=POP[bits[j]]
    return index+POP[bits[u>>3]&((1<<(u&7))-1)]


@njit
def limits(p,u,fail,even):
    n=len(p)
    up_fail=has(fail,u)
    down_fail=has(fail,FACT[n]-1-u)
    low,high=0,n
    inverse=np.empty(n,dtype=np.int64)
    for i in range(n):
        inverse[p[i]]=i
    if not up_fail:
        for x in range(n):
            if not has(even,deletion(p,inverse[x])):
                high=x
                break
    if not down_fail:
        for x in range(n-1,-1,-1):
            if not has(even,FACT[n-1]-1-deletion(p,inverse[x])):
                low=x+1
                break
    return low,high


@njit
def successors(p,low,high):
    n=len(p)
    weights=np.empty(n-1,dtype=np.int64)
    rank=0
    seen=0
    for i in range(n-1,0,-1):
        v=p[i]-int(p[i]>p[0])
        weights[v]=FACT[n-i]
        rank+=POP[seen&((1<<v)-1)]*weights[v]
        seen|=1<<v
    lo=low-int(low>p[0])
    hi=high-int(high>p[0])
    ranks=np.empty(hi-lo+1,dtype=np.int64)
    for k in range(n-1,lo-1,-1):
        if k<=hi:
            ranks[k-lo]=rank
        if k:
            rank+=weights[k-1]
    return ranks


@njit
def visit(u,index,n,internal,offsets,fail,even,depth):
    if depth[index]!=0:
        assert depth[index]!=-1, "directed cycle in internal graph"
        return depth[index]
    depth[index]=-1
    p=np.empty(n,dtype=np.int64)
    decode(u,n,p)
    low,high=limits(p,u,fail,even)
    best=1
    for v in successors(p,low,high):
        if has(internal,v):
            d=1+visit(v,compact(internal,offsets,v),n,internal,offsets,fail,even,depth)
            best=max(best,d)
    assert best<=32767
    depth[index]=best
    return best


@njit
def fill(n,internal,offsets,fail,even,depth,begin,end):
    for j in range(begin,end):
        mask=int(internal[j])
        while mask:
            bit=mask & -mask
            u=8*j+POP[bit-1]
            visit(u,compact(internal,offsets,u),n,internal,offsets,fail,even,depth)
            mask^=bit


@njit
def verify_predecessors(n,internal,offsets,fail,even,depth):
    """Independently check the potential against all LEFT insertions.

    Prepending rank k has lexicographic number k*(n-1)!+rank(prefix);
    this never uses the DFS successor-number formula.
    """
    p=np.arange(n,dtype=np.int64)
    inverse=np.empty(n,dtype=np.int64)
    arcs=0
    index=0
    for byte in range(len(internal)):
        mask=int(internal[byte])
        while mask:
            bit=mask & -mask
            u=8*byte+POP[bit-1]
            mask^=bit
            decode(u,n,p)
            for j in range(n):
                inverse[p[j]]=j
            low,high=0,n
            if not has(fail,u):
                for x in range(n-1,-1,-1):
                    if not has(even,deletion(p,inverse[x])):
                        low=x+1
                        break
            if not has(fail,FACT[n]-1-u):
                for x in range(n):
                    if not has(even,FACT[n-1]-1-deletion(p,inverse[x])):
                        high=x
                        break
            base=deletion(p,n-1)
            for k in range(low-int(low>p[-1]),high-int(high>p[-1])+1):
                prev=k*FACT[n-1]+base
                if has(internal,prev):
                    assert depth[compact(internal,offsets,prev)]>depth[index]
                    arcs+=1
            index+=1
    assert index==len(depth)
    return arcs

def run(r,audit_edges,double_empty):
    assert __debug__ and 3<=r<=7
    n=2*r-1
    start=monotonic()
    small=prior=np.zeros(1,dtype=np.uint8)
    for size in range(2,n+1):
        bits,count=failure_table(size,small,prior)
        small,prior=prior,bits
        print("failed near-perfect",size,count,"elapsed",round(monotonic()-start,2),flush=True)
    even,fail=small,prior
    internal=np.empty_like(fail)
    # n>=5 gives factorial divisible by eight. Reflection in rank is value complement.
    assert FACT[n]%8==0
    for j in range(0,len(fail),1<<20):
        k=min(j+(1<<20),len(fail))
        other=BIT_REVERSE[fail[::-1][j:k]]
        internal[j:k]=fail[j:k]&other if double_empty else fail[j:k]|other
    offsets=pack(internal)
    depth=np.zeros(int(offsets[-1]),dtype=np.int16)
    print("internal vertices",len(depth),flush=True)
    for j in range(0,len(internal),1<<24):
        fill(n,internal,offsets,fail,even,depth,j,min(j+(1<<24),len(internal)))
    assert np.all(depth>0)
    if double_empty:
        print("longest double-empty run",r,int(depth.max()) if len(depth) else 0,flush=True)
        return
    if audit_edges:
        arcs=verify_predecessors(n,internal,offsets,fail,even,depth)
        print("potential verified on internal edges",arcs,flush=True)
    longest=int(depth.max())+n+1
    if r<7:
        assert longest=={3:11,4:25,5:43,6:65}[r]
    print("FULL GRAPH longest avoiding length",r,longest,"threshold",longest+1,
          "elapsed",round(monotonic()-start,2),flush=True)
    # Recover a maximal internal path, including the exterior source and sink.
    idx=int(depth.argmax())
    block=int(np.searchsorted(offsets,idx,side="right"))-1
    u=next(t for t in range(block*64,min((block+1)*64,FACT[n]))
           if has(internal,t) and compact(internal,offsets,t)==idx)
    p=np.empty(n,dtype=np.int64)
    decode(u,n,p)
    a=tuple(map(int,p))
    for k in range(n+1):
        trial=(k,)+tuple(x+(x>=k) for x in a)
        if avoids(trial):
            a=trial
            break
    else:
        raise AssertionError("missing incoming edge")
    while True:
        d=depth[compact(internal,offsets,u)]
        lo,hi=limits(p,u,fail,even)
        ranks=successors(p,lo,hi)
        for k in range(lo,hi+1):
            v=ranks[k-int(k>p[0])-(lo-int(lo>p[0]))]
            if (d==1 and not has(internal,v)) or (
                d>1 and has(internal,v) and depth[compact(internal,offsets,v)]==d-1
            ):
                a=grow(a,k,n)
                break
        else:
            raise AssertionError("missing successor")
        if d==1:
            break
        u=v
        decode(u,n,p)
        assert tuple(p)==pattern(a[-n:])
    assert len(set(a))==len(a)==longest
    assert all(avoids(a[i:i+n+1]) for i in range(longest-n))
    print("full witness",a,flush=True)


def audit_logic():
    from itertools import permutations
    from random import Random
    from graph import asc
    from verify import rectangle_score
    from explore_five_block import core,attach
    from general_bounds import wing_signs

    def reference(w):
        v=pattern(w)
        if len(v)%2:
            v=v+(len(v),)  # universal ascending neighbor for the exposed vertex
        return rectangle_score(np.array(v))==len(v)

    small=prior=np.zeros(1,dtype=np.uint8)
    for n in range(2,10):
        bits,count=failure_table(n,small,prior)
        small,prior=prior,bits
        for u,p in enumerate(permutations(range(n))):
            v=p+(n,) if n%2 else p
            assert bool(has(bits,u))!=asc(v)
        asc.cache_clear()
        print("exhaustive near-perfect table",n,count,flush=True)
    rng=Random(20261127)
    for r in range(6,11):
        w=attach(core(r),wing_signs(r),wing_signs(r))
        samples=0
        for n in (2*r-1,2*r):
            words=[tuple(rng.sample(range(n),n)) for _ in range(200)]
            words.extend(w[i:i+n] for i in range(len(w)-n+1))
            for word in words:
                p=pattern(word)
                q=p[1:]
                predicted=(n%2 and reference(q)) or any(
                    y>p[0] and reference(q[:i]+q[i+1:]) for i,y in enumerate(q))
                assert bool(predicted)==reference(p)
                samples+=1
        print("sampled prepend recurrence",r,samples,flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--r",type=int,default=7)
    parser.add_argument("--audit-edges",action="store_true")
    parser.add_argument("--audit-logic",action="store_true")
    parser.add_argument("--double-empty",action="store_true")
    args=parser.parse_args()
    if args.audit_logic:
        audit_logic()
    else:
        run(args.r,args.audit_edges,args.double_empty)



