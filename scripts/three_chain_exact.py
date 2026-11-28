"""Enumerate canonical three-chain words and close their forced comparisons.
Check extinction at length 3r and audit a witness of length 3r-1.
"""
import argparse
import networkx as nx
from functools import cache
from itertools import combinations
from collections import Counter
from separable_exact import deficiencies
from graph import pattern
from pairing_checks import check



def tier_rank(word):
    return pattern(tuple(i-len(word)*v for i,v in enumerate(word)))


@cache
def subset_match(adjacency,remaining):
    if not remaining:
        return True
    bit=remaining & -remaining
    choices=adjacency[bit.bit_length()-1] & (remaining^bit)
    while choices:
        other=choices & -choices
        if subset_match(adjacency,remaining^bit^other):
            return True
        choices ^= other
    return False


@cache
def perfect_masks(adjacency, remaining):
    vertices=[i for i in range(len(adjacency)) if remaining>>i&1]
    g=nx.Graph()
    g.add_nodes_from(vertices)
    g.add_edges_from((i,j) for j in vertices for i in vertices if i<j and adjacency[i]>>j&1)
    result=subset_match(adjacency,remaining)
    assert result==(2*len(nx.max_weight_matching(g,maxcardinality=True))==len(vertices))
    return result


def odd_ordered(w):
    odd=[d for d in range(3) if w.count(d)%2]
    return len(odd)==2 and max(i for i,x in enumerate(w) if x==odd[0])<w.index(odd[1])


def first_windows(n):
    # A bad full window has exactly two odd colours. Projected onto those
    # colours it consists of the smaller colour followed by the larger.
    for even in range(3):
        a,b=[v for v in range(3) if v!=even]
        for k in range(0,n-1,2):
            for places in combinations(range(n),k):
                rest=sorted(set(range(n))-set(places))
                for split in range(1,len(rest),2):
                    w=[even]*n
                    for i,pos in enumerate(rest):
                        w[pos]=a if i<split else b
                    if w[0]==0 and (2 not in w or 1 in w[:w.index(2)]):
                        yield tuple(w)


def three(r):
    # For every bidirectionally avoiding permutation its canonical word occurs
    # here. Each window has two odd colours, with every edge between them descending.
    n=2*r
    @cache
    def bad(w):
        return odd_ordered(w) and deficiencies(tier_rank(w))[0]>0
    counts=Counter()
    first=None
    closure_first=None
    def visit(w):
        nonlocal first,closure_first
        if len(w)<3*r:
            for d in range(3):
                if bad(w[-(n-1):]+(d,)):
                    visit(w+(d,))
            return
        counts['words']+=1
        assert all(deficiencies(tier_rank(w[s:s+n]))[0]>0 for s in range(r+1))
        if all(a<=b for a,b in zip(w[:-2],w[1:-1])):
            counts['sorted except final']+=1
        adj=[0]*len(w)
        for s in range(r+1):
            odd=[d for d in range(3) if w[s:s+n].count(d)%2]
            assert len(odd)==2
            for i in range(s,s+n):
                if w[i]!=odd[0]:
                    continue
                for j in range(s,s+n):
                    if w[j]==odd[1]:
                        adj[i]|=1<<j
                        adj[j]|=1<<i
        for s in range(r+1):
            a=tuple((z>>s)&((1<<n)-1) for z in adj[s:s+n])
            if perfect_masks(a,(1<<n)-1):
                counts['forced']+=1
                return
        if first is None:
            first=w
        # Ascending-available pairs implied by known comparisons. Testing one
        # additional edge on a window can force its orientation throughout.
        order=[set() for _ in w]
        for i,c in enumerate(w):
            for j in range(i+1,len(w)):
                if c>=w[j]:
                    order[i].add(j)
                if adj[i]>>j&1:
                    order[j].add(i)
        while True:
            before=sum(map(len,order))
            for z in range(len(w)):
                for row in order:
                    if z in row:
                        row.update(order[z])
            for s in range(r+1):
                up=tuple(sum(1<<j for j in range(n) if
                             s+max(i,j) in order[s+min(i,j)]) for i in range(n))
                down=tuple(sum(1<<j for j in range(n) if
                               s+min(i,j) in order[s+max(i,j)]) for i in range(n))
                mask=(1<<n)-1
                if perfect_masks(up,mask) or perfect_masks(down,mask):
                    counts['closure']+=1
                    return
                for j in range(n):
                    for i in range(j):
                        if s+i not in order[s+j] and s+j not in order[s+i]:
                            rest=mask^(1<<i)^(1<<j)
                            if perfect_masks(up,rest):
                                order[s+j].add(s+i)
                            elif perfect_masks(down,rest):
                                order[s+i].add(s+j)
            if any(i in row for i,row in enumerate(order)):
                counts['cycle']+=1
                return
            if sum(map(len,order))==before:
                break
        counts['unresolved']+=1
        if closure_first is None:
            closure_first=w
    for w in first_windows(n):
        if bad(w):
            visit(w)
    print('three',r,dict(counts),'first odd-only gap',first,'first closure gap',closure_first,flush=True)
    if first:
        # Concrete tier lift realizes this ascending-avoiding word. Audit BOTH
        # directions to distinguish incomplete inference from an actual counterexample.
        v=[i-len(first)*c for i,c in enumerate(first)]
        print('tier lift descending starts',[s for s in range(r+1) if check(v[s:s+n])[1]],flush=True)
    assert counts['words']==counts['forced']+counts['closure']+counts['cycle']+counts['unresolved']
    assert counts['unresolved']==0, counts
    tiers=([2]*(r-1)+[1]*(r+1)+[0]*(r-1) if r%2==0 else
           [0]+[3]*(r-2)+[2]+[1]*(2*r-1))
    witness=[i+len(tiers)*d for i,d in enumerate(tiers)]
    ranks=[]
    for j,x in enumerate(witness):
        ranks.append(1+max((ranks[i] for i in range(j) if witness[i]>x),default=0))
    assert len(witness)==3*r-1 and max(ranks)<=3
    assert all(check(witness[s:s+n])==(False,False) for s in range(r))
    print('three-chain threshold',r,3*r,flush=True)
    perfect_masks.cache_clear()
    subset_match.cache_clear()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('r', type=int, nargs='+', choices=range(2, 10))
    for r in parser.parse_args().r:
        three(r)
