"""Integer normal form for periodic local comparisons, with a period obstruction.

Keys are compared lexicographically. The first and last coordinates need not
be encoded in a single integer for the two-sided infinite sequence.
"""
from itertools import permutations
from random import Random

import networkx as nx
import numpy as np

from explore_five_block import avoids, bounds, core, attach
from general_bounds import wing_signs
from graph import insert, pattern


def arcs_for(a, period, n):
    arcs = set()
    for t in range(len(a)):
        q,i = divmod(t,period)
        for u in range(t+1,min(t+n,len(a))):
            p,j = divmod(u,period)
            arcs.add((i,j,p-q) if a[t]<a[u] else (j,i,q-p))
    return arcs


def normal_form(period, arcs):
    g = nx.DiGraph()
    g.add_nodes_from(range(period))
    g.add_edges_from((i,j) for i,j,_ in arcs)
    components = nx.condensation(g)
    part = [0]*period
    offsets = [0]*period
    signs = [0]*period
    for layer,k in enumerate(nx.topological_sort(components)):
        group = components.nodes[k]['members']
        edges = [(i,j,h) for i,j,h in arcs if i in group and j in group]
        for sign in (1,-1):
            b = dict.fromkeys(group,0)
            for _ in group:
                changed = False
                for i,j,h in edges:
                    target = b[i]+1-sign*period*h
                    if target>b[j]:
                        b[j] = target
                        changed = True
                if not changed:
                    break
            else:
                continue
            for i in group:
                part[i],offsets[i],signs[i] = layer,b[i],sign
            break
        else:
            return None
    def key(t):
        q,i = divmod(t,period)
        return (part[i],offsets[i]+q*period*signs[i],i)
    assert all(key(i)<key(j+h*period) for i,j,h in arcs)
    return key,part,signs


def divisible_pairs(r, L, part, signs, key):
    assert r>=L and 2*r%L == 0
    group = sorted(part)[L//2]
    low = {i for i,x in enumerate(part) if x<group}
    high = {i for i,x in enumerate(part) if x>group}
    middle = [i for i,x in enumerate(part) if x==group]
    s = signs[middle[0]]
    d = abs(len(low)-len(high))
    (low if len(low)<len(high) else high).update(middle[:d])
    remaining = set(middle[d:])
    if s<0:
        low,high = high,low
    height = 0
    prefix = [0]
    for i in range(L):
        height += int(i in low)-int(i in high)
        prefix.append(height)
    assert height==0
    start = prefix.index(min(prefix))%L
    pairs = []
    for b in range(start,start+2*r,L):
        stack = []
        for t in range(b,b+L):
            if t%L in low:
                stack.append(t)
            if t%L in high:
                pairs.append((stack.pop(),t))
        assert not stack
    copies=2*r//L
    chains=[list(range(t,start+2*r,L)) for t in range(start,start+L) if t%L in remaining]
    if copies%2:
        assert copies>=3 and len(chains)%2==0
        for first,second in zip(chains[::2],chains[1::2]):
            if (key(first[0])<key(second[-1]))!=(s>0):
                first,second=second,first
            pairs.append((first.pop(0),second.pop()))
    for chain in chains:
        pairs.extend(zip(chain[::2],chain[1::2]))
    assert sorted(x for pair in pairs for x in pair)==list(range(start,start+2*r))
    return s,pairs


def median_rotation(r,L,part,signs,key,M):
    """A full even period, or an odd period with its first opener removed."""
    assert M in (2*r,2*r+1) and M%L==0
    order=sorted(range(M),key=key)
    s=signs[order[M//2]%L]
    if s<0:
        order.reverse()
    opens=set(order[:(M+1)//2])
    prefix=[0]
    for i in range(M):
        prefix.append(prefix[-1]+(1 if i in opens else -1))
    # Last minimum among pre-end prefixes makes every nonempty rotated
    # prefix strictly positive when the total is +1.
    start=max(i for i in range(M) if prefix[i]==min(prefix[:-1]))
    skip=M%2
    stack=[]
    pairs=[]
    for t in range(start+skip,start+M):
        if t%M in opens:
            stack.append(t)
        else:
            pairs.append((stack.pop(),t))
    assert not stack and sorted(x for pair in pairs for x in pair)==list(range(start+skip,start+M))
    assert all((key(i)<key(j))==(s>0) for i,j in pairs)
    return s,pairs

def check_small():
    for r in (3,4,5):
        n=2*r
        count=0
        for p in permutations(range(n-1)):
            lo,hi=bounds(np.array(p))
            for k in range(lo,hi+1):
                w=insert(p,k)
                for L in range(1,r+1):
                    if pattern(w[L:])!=pattern(w[:-L]):
                        continue
                    out=normal_form(L,arcs_for(w,L,n))
                    assert out is not None
                    key,part,signs=out
                    assert pattern([key(i) for i in range(n)])==w
                    if L<=r and 2*r%L==0:
                        s,pairs=divisible_pairs(r,L,part,signs,key)
                        assert all((key(i)<key(j))==(s>0) for i,j in pairs)
                    for M in (n,n+1):
                        if M%L==0:
                            median_rotation(r,L,part,signs,key,M)
                    count+=1
        print("overlapping avoiding word/period instances",r,count,flush=True)


def trials():
    rng=Random(20261127)
    for r in range(3,11):
        n=2*r
        misses=0
        divtests=0
        for trial in range(1400):
            L=rng.randrange(1,4*r+1)
            layer_count=rng.randint(1,L)
            layer=rng.choices(range(layer_count),k=L)
            s=rng.choices([-1,1],k=layer_count)
            b=rng.choices(range(-2*L,2*L+1),k=L)
            def src(t):
                q,i=divmod(t,L)
                return layer[i],b[i]+q*s[layer[i]],i
            a=[src(i) for i in range(L+n-1)]
            edges=arcs_for(a,L,n)
            key,part,signs=normal_form(L,edges)
            assert all(pattern(a[t:t+n])==pattern([key(t+j) for j in range(n)])
                       for t in range(L))
            if L<=r and 2*r%L==0:
                sign,pairs=divisible_pairs(r,L,part,signs,key)
                assert all((a[i]<a[j])==(sign>0) for i,j in pairs)
                divtests+=1
            for M in (n,n+1):
                if M%L==0:
                    s0,pairs0=median_rotation(r,L,part,signs,key,M)
                    assert all((src(i)<src(j))==(s0>0) for i,j in pairs0)
            misses+=all(avoids(a[t:t+n]) for t in range(L))
            if misses:
                raise AssertionError(("cycle",r,L,layer,s,b))
        # Adversarial periods: take a long avoider and repeat its core or the
        # entire witness as distinct bands; check the seam at every phase.
        adversarial=0
        if r>=5:
            for v in (core(r),attach(core(r),wing_signs(r),wing_signs(r))):
                L=len(v)
                a=[(v[i%L],(-1)**(i%L)*(i//L)) for i in range(L+n-1)]
                assert any(not avoids(a[t:t+n]) for t in range(L))
                adversarial+=1
        print("period search",r,1400,divtests,adversarial,"cycles",misses,flush=True)


if __name__=="__main__":
    assert __debug__
    check_small()
    trials()


