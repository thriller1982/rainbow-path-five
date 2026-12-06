"""Small non-exhaustive stress test. Distinct from the local pattern check."""
from collections import defaultdict, Counter
from random import Random
from resource import getrusage, RUSAGE_SELF
rng=Random(51323)

def has_path(edges, k):
    graph=defaultdict(list)
    for (x,y),c in edges.items():
        graph[x].append((y,c))
        graph[y].append((x,c))
    def go(x, prefix, colors):
        if len(prefix)==k+1: return True
        for y,c in graph[x]:
            if y not in prefix and c not in colors and go(y, prefix+(y,), colors|{c}):
                return True
        return False
    return any(go(v,(v,),set()) for v in tuple(graph))

def random_proper(edges,n,variant,base):
    if variant==0:
        order=list(edges); rng.shuffle(order)
        incident=defaultdict(set); out={}
        for x,y in order:
            c=rng.choice([a for a in range(2*n+1) if a not in incident[x]|incident[y]])
            out[(x,y)]=c; incident[x].add(c); incident[y].add(c)
        return out
    out={e:base[e] for e in edges}
    for _ in range(10*variant):
        a,b=rng.sample(range(n+2),2)
        inc=defaultdict(list)
        for e,c in out.items():
            if c in (a,b):
                for v in e: inc[v].append(e)
        if not inc: continue
        queue=[rng.choice(tuple(inc))]; switched=set()
        while queue:
            u=queue.pop()
            for e in inc[u]:
                if e in switched: continue
                switched.add(e); queue.extend(e)
        for e in switched: out[e]=b if out[e]==a else a
    return out

counts=Counter()
for n in range(4,8):
    base={(v,v^(1<<i)):i for v in range(1<<n) for i in range(n) if v&(1<<i)==0}
    for j in range(600):
        p=rng.choice((0.42,0.6,0.7,0.8,0.9,0.95,1))
        edges=[e for e in base if rng.random()<p]
        out=random_proper(edges,n,j%3,base)
        degree=Counter(v for e in out for v in e)
        for v in degree:
            colors=[c for e,c in out.items() if v in e]
            assert len(colors)==len(set(colors))
        threshold=bool(degree) and 2*len(out)>=5*len(degree)
        rainbow=has_path(out,5)
        counts['cube cases']+=1
        counts['cube cases at or above 5']+=threshold
        counts['cube cases with no five-edge path']+=not rainbow
        assert rainbow or not threshold, (n,j)

# Affine-plane incidence over F5, then retain arbitrary edges: a K2,3-free
# bipartite family outside the cube setting. Vertical lines indexed 25..29.
affine={}
for x in range(5):
    for y in range(5):
        v=x*5+y
        for m in range(5):
            l=m*5+(y-m*x)%5
            affine[v,25+l]=m
        affine[v,50+x]=5
# The base slope colors would NOT be proper at line vertices. Use only greedy.
for j in range(80):
    p=rng.choice((0.65,0.85,0.95,1))
    edges=[e for e in affine if rng.random()<p]
    out=random_proper(edges,6,0,affine)
    degrees=Counter(v for e in out for v in e)
    threshold=bool(degrees) and 2*len(out)>=5*len(degrees)
    rainbow=has_path(out,5)
    counts['affine cases']+=1
    counts['affine cases at or above 5']+=threshold
    assert rainbow or not threshold
for k,v in counts.items(): print(k,v)
print('peak RSS:',getrusage(RUSAGE_SELF).ru_maxrss,'KiB')
