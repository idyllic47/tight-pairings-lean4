"""Independent rectangle and maximum-matching checks for finite windows."""
import numpy as np
import networkx as nx
from numba import njit
from graph import pattern
from verify import rectangle_score

def check(w):
    p = np.array(pattern(w))
    assert len(set(w)) == len(w)
    result = []
    for v in (p, -p):
        g = nx.Graph()
        g.add_nodes_from(range(len(w)))
        g.add_edges_from((i,j) for j in range(len(w)) for i in range(j) if v[i]<v[j])
        score = rectangle_score(np.argsort(np.argsort(v)))
        size = len(nx.max_weight_matching(g,maxcardinality=True))
        assert score == 2*len(w)-2*size, (v,score,size)
        result.append(2*size==len(w))
    return tuple(result)


@njit
def climb(v,b,child,base,parent,mate,contract):
    while base[v]!=b:
        contract[base[v]]=True
        contract[base[mate[v]]]=True
        parent[v]=child
        child=mate[v]
        v=parent[child]

@njit
def matching(w,sg):
    n=len(w)
    mate=np.full(n,-1)
    for root in range(n):
        if mate[root]>=0:continue
        base=np.arange(n)
        used=np.zeros(n,np.bool_)
        parent=np.full(n,-1)
        queue=np.empty(n,np.int64)
        queue[0]=root
        used[root]=True
        front,tail=0,1
        target=-1
        while front<tail and target<0:
            v=queue[front]
            front+=1
            for u in range(n):
                if base[u]==base[v] or mate[v]==u or (v-u)*(w[v]-w[u])*sg<=0:continue
                if u==root or (mate[u]>=0 and parent[mate[u]]>=0):
                    seen=np.zeros(n,np.bool_)
                    a=base[v]
                    while True:
                        seen[a]=True
                        if mate[a]<0:break
                        a=base[parent[mate[a]]]
                    b=base[u]
                    while not seen[b]:b=base[parent[mate[b]]]
                    contracted=np.zeros(n,np.bool_)
                    climb(v,b,u,base,parent,mate,contracted)
                    climb(u,b,v,base,parent,mate,contracted)
                    for i in range(n):
                        if contracted[base[i]]:
                            base[i]=b
                            if not used[i]:
                                used[i]=True
                                queue[tail]=i
                                tail+=1
                elif parent[u]<0:
                    parent[u]=v
                    if mate[u]<0:
                        target=u
                        break
                    p=mate[u]
                    used[p]=True
                    queue[tail]=p
                    tail+=1
        while target>=0:
            prev=parent[target]
            follow=mate[prev]
            mate[target]=prev
            mate[prev]=target
            target=follow
    return np.sum(mate>=0)//2

