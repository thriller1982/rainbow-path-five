"""Enumerates color equality patterns, rejecting actual simple paths by DFS.
One candidate edge at a time (or a pair at the leaf), not a whole-graph proof.
"""
from collections import defaultdict
from itertools import product
from resource import getrusage, RUSAGE_SELF

def rainbow_endpoint(adj, starts, length):
    def dfs(v, visited, used, left):
        if not left:
            return True
        return any(dfs(w, visited|{w}, used|{c}, left-1)
                   for w,c in adj[v] if w not in visited and c not in used)
    return any(dfs(v, {v}, set(), length) for v in starts)

def permitted(edges, high=(), no_square=()):
    adj = defaultdict(list)
    for x,y,c in edges:
        if c in {b for _,b in adj[x]} or c in {b for _,b in adj[y]}:
            return False
        adj[x].append((y,c))
        adj[y].append((x,c))
    if rainbow_endpoint(adj, tuple(adj), 5) or rainbow_endpoint(adj, high, 4):
        return False
    for v in no_square:
        for x,a in adj[v]:
            for y,b in adj[x]:
                if y==v: continue
                for z,c in adj[y]:
                    if z in (v,x): continue
                    for w,d in adj[z]:
                        if w==v and len({a,b,c,d})==4:
                            return False
    return True

trials=survivors=0
def check(base, added, allowed, high=('v',), no_square=()):
    global trials,survivors
    used={c for _,_,c in base}
    palette=tuple(sorted(used))+tuple(range(20,20+len(added)))
    for colors in product(palette,repeat=len(added)):
        trials+=1
        if permitted(base+tuple((x,y,c) for (x,y),c in zip(added,colors)),
                     high,no_square):
            survivors+=1
            assert allowed(colors), (base,added,colors)

square=(('v','x',1),('x','y',2),('y','z',3),('z','v',4),('v','w',5))
check(square,(('w','u'),),lambda c:c[0] in (2,3))
check(square+(('w','u',2),),(('u','z'),),lambda c:False)
for s in ('x','p'):
    check(square+(('w','u',2),),(('u',s),),lambda c:c[0] in (3,4,5))

base=(('v','x',1),('x','y',2),('y','z',3),('v','w',4))
def bcheck(base, added, allowed, high=('v',)):
    check(base,added,allowed,high,('v',))
bcheck(base,(('v','z'),),lambda c:c[0]==2)
bcheck(base,(('w','y'),),lambda c:c[0]==1)
bcheck(base,(('w','u'),),lambda c:c[0] in (1,2,3))
B=base+(('w','y',1),)
bcheck(B,(('z','s'),),lambda c:c[0]==1,('v','y'))
bcheck(B+(('v','z',2),('v','t',5)),(('t','s'),),lambda c:c[0]==3,('v','y'))
# Above checks both ends of the reasoning: deg(t)>=3 also requires a second color.
bcheck(B+(('v','z',2),('v','t',5)),(('t','s'),('t','p')),lambda c:False,('v','y'))

bcheck(base,(('w','u'),),lambda c:c[0] in (1,2),('v','u'))
for a in (1,2):
    B=base+(('w','u',a),('v','t',5))
    bcheck(B,(('t','u'),),lambda c:False,('v','u'))
    for s in ('y','p'):
        bcheck(B,(('t',s),),lambda c:c[0]==a,('v','u'))

# Independently verify the 4- vs 5-edge distinction and that a genuine 5-regular
# equality obstruction for general graphs is the folded Q4, not a cube subgraph.
def cube(n):
    return tuple((v,v^(1<<i),i+1) for v in range(1<<n)
                 for i in range(n) if (v>>i)&1==0)
assert permitted(cube(4))
assert not permitted(cube(5))
folded=cube(4)+tuple((v,v^15,5) for v in range(8))
assert permitted(folded)
def plain_endpoint(adj, start, here, seen, left):
    if left==1:
        return start in adj[here]
    return any(plain_endpoint(adj,start,v,seen|{v},left-1)
               for v in adj[here] if v not in seen)
adj=defaultdict(set)
for u,v,c in folded:
    adj[u].add(v); adj[v].add(u)
assert all(len(N)==5 for N in adj.values()) and len(adj)==16
assert plain_endpoint(adj,0,0,{0},5)
print(f'local assignments tried: {trials}; survived DFS checks: {survivors}')
print('all implications passed; Q4, Q5 and folded Q4 boundary tests passed')
print(f"peak RSS: {getrusage(RUSAGE_SELF).ru_maxrss} KiB")
