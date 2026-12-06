---
title: "Average Degree Five Forces a Five-Edge Rainbow Path"
subtitle: "A local proof for properly edge-colored bipartite graphs without a K(2,3)"
author: "thriller1982"
lang: en
geometry: "a4paper,margin=25mm"
fontsize: 11pt
colorlinks: true
header-includes:
  - \clubpenalty=10000
  - \widowpenalty=10000
---

**Abstract.** Every proper edge-coloring of a nonempty finite simple bipartite graph with average degree at least five and with no subgraph isomorphic to $K_{2,3}$ contains a rainbow simple path on five edges. In particular, this proves the five-edge case of the average-degree path conjecture of Crawford, Sankar, Schildkraut and Spiro for arbitrary subgraphs of hypercubes. The argument includes the equality case and uses no restriction on colors shared across different coordinate directions.

## Statement, conventions, and boundary

An edge-coloring is proper when edges incident to a common vertex have different colors. A rainbow path on $r$ edges has $r+1$ distinct vertices and uses $r$ distinct edge colors. A word such as $vxyz$ denotes the successive vertices of a path. A word such as $vxyzv$ denotes a four-cycle, not a simple path. Write $c(ab)$ for the color of an edge and $d(a)$ for a vertex degree. Excluding $K_{2,3}$ as a subgraph is equivalent here to requiring that any two distinct vertices in the same part have at most two common neighbors.

**Theorem.** A nonempty finite simple bipartite graph containing no $K_{2,3}$, not even as a non-induced subgraph, and having average degree at least five contains a five-edge rainbow simple path in every proper edge-coloring.

A hypercube is bipartite by parity of Hamming weight. Distinct vertices sharing a neighbor in a hypercube differ in exactly two coordinates, and have at most two common neighbors, one for each possible first flip. Both properties are inherited by arbitrary subgraphs. The coordinate coloring of the four-dimensional cube shows that average degree four is insufficient. We neither identify the optimal real threshold between four and five nor claim a corresponding result for six-edge paths.

## Preliminary restrictions

Assume a counterexample exists. Delete vertices of current degree at most two, one at a time. At each deletion $2|E|-5|V|$ strictly increases. The process cannot reach the one-vertex graph, on which that quantity is negative, let alone the empty graph. Hence we may assume minimum degree at least three, and all subsequent degrees are in this remaining graph.

**Endpoints of four-edge rainbow paths.** If $vxyzr$ is a four-edge rainbow path, every edge from $v$ of a new color must lead to an old vertex, since otherwise it extends the path. By simplicity and bipartiteness the only eligible old neighbor is $z$; the edge to $x$ already has a path color. A new edge $vz$ creates a rainbow four-cycle. Thus a vertex of degree at least six cannot be the endpoint of a four-edge rainbow path: it has at least two fresh-colored edges but at most one eligible old neighbor. In the absence of rainbow four-cycles, the same endpoint exclusion holds for degree at least five.

**A fresh attachment at a rainbow four-cycle.** Write the cycle $vxyzv$ with consecutive colors $1,2,3,4$, and let $vw$ have color $5$. The vertex $w$ is outside the cycle and cannot meet $x,z$ because they are in its part. It cannot meet $y$ either, because then $v,y$ have three common neighbors $x,z,w$. Each $u\in N(w)\setminus\{v\}$ is therefore outside the cycle, and $uwvxyz$ and $uwvzyx$ are both simple five-edge paths. Their color constraints intersect in $\{5,2,3\}$, and properness excludes $5$ at $w$. Thus $c(wu)\in\{2,3\}$ and $d(w)\le3$.

**The minimum-degree-five case.** If every degree is at least five, a rainbow four-cycle permits a fresh attachment at one vertex, contradicting $d(w)\le3$. Now construct a four-edge rainbow path greedily from a vertex $p_0$. After $i$ edges, properness prohibits at most $i$ edges at the endpoint by color; this already counts the predecessor. At lengths zero, one and two, there is no other old endpoint eligible by bipartiteness. At length three, the only other eligible endpoint is $p_0$, costing at most one additional edge. Thus each step forbids at most four edges and the four-edge path exists. At $p_0$ a fresh-colored edge exists, and by the endpoint restriction it must extend the path or create a rainbow four-cycle. The latter was ruled out, a contradiction. This includes the five-regular case; the greedy argument allows ordinary, non-rainbow four-cycles and accounts for their closing edges.

## The local pairing claim

Call vertices of degree at least six *high*. For each high vertex $v$ we construct a set $L(v)\subseteq N(v)$ with $|L(v)|\ge d(v)-4$. Each $w\in L(v)$ has degree at most four and has $v$ as its only high neighbor.

### Case A: the high vertex lies on a rainbow four-cycle

Use the cycle labeling above and take $L(v)$ to be the neighbors via colors outside that cycle. There are at least $d(v)-4$ of them. For $w\in L(v)$, label $c(vw)=5$; the fresh-attachment restriction gives $d(w)\le3$. Take any $u\in N(w)\setminus\{v\}$; it is outside the cycle and $c(wu)\in\{2,3\}$. By reversing the cycle and relabeling its colors, assume $c(wu)=2$.

For $s\in N(u)\setminus\{w,z\}$, bipartiteness excludes $s=v,y$, so $suwvzy$ is simple. Hence $c(us)\in\{3,4,5\}$. If $uz$ exists, the four-edge paths $vxyzu$ and $vwuzy$ each start at the high vertex $v$, and their endpoint restrictions force
$$
c(uz)\in\{1,2,3\}\cap\{5,2,3\}=\{2,3\}.
$$
Color $2$ is already used on $uw$ and color $3$ on $zy$, so $uz$ does not exist. Properness now gives $d(u)\le4$, excluding any second high neighbor of $w$.

### Case B: the high vertex lies on no rainbow four-cycle

From $v$ grow a three-edge rainbow path $vxyz$, using minimum degree three. After two edges the only earlier vertex other than the predecessor is in the endpoint's part, so the third edge cannot hit it. Label its colors $1,2,3$. If $vz$ exists it has color $2$: the possible closing edge must repeat a path color, and properness excludes $1$ and $3$.

Let $L(v)$ be the neighbors through colors outside $\{1,2,3\}$. Then $|L(v)|\ge d(v)-3$. For $w\in L(v)$ label $c(vw)=4$; $w\notin\{x,y,z\}$ and $wx,wz$ are impossible. If $wy$ is present, the four-cycle $vxywv$ cannot be rainbow and properness at $y,w$ excludes $2,4$ for $wy$, so $c(wy)=1$. For any $u\in N(w)\setminus\{v,y\}$, $uwvxyz$ is a five-edge simple path, forcing $c(wu)\in\{1,2,3\}$. These restrictions give $d(w)\le4$. We exclude a second high neighbor in two subcases.

**B1: $wy$ exists and $y$ is high.** For $s\in N(z)\setminus\{v,y\}$, the four-edge paths $vxyzs$ and $vwyzs$ start at high $v$. Both are simple: $s$ is in the part of $v,y$ and is not one of them. Their restrictions put $c(zs)$ in $\{1,2,3\}\cap\{4,1,3\}$, and properness excludes $3$, so $c(zs)=1$. Since $d(z)\ge3$, edge $vz$ must exist and has color $2$. Choose $vt$ with color $b\notin\{1,2,3,4\}$; $t$ is outside the vertices exhibited so far. The common neighbors $x,w$ of $v,y$ exclude $ty$. For each $s\in N(t)\setminus\{v\}$, $yzvts$ is now a simple four-edge path starting from high $y$: $s\ne y$ because $ty$ is absent, and $s\ne z,t$ by bipartiteness. The restriction forces $c(ts)\in\{2,3\}$ (properness excludes $b$). Minimum degree three guarantees an edge $ts$ of color $2$. Then $stvwyz$ is a five-edge simple path of colors $2,b,4,1,3$, a contradiction.

**B2: $u\in N(w)\setminus\{v,y\}$ is high.** The four-edge simple path $uwvxy$ forces $a=c(wu)\in\{1,2\}$: its earlier restriction was $a\in\{1,2,3\}$, and $a=3$ would give a four-edge rainbow path starting at high $u$. Choose $vt$ of color $b\notin\{1,2,3,4\}$. The vertex $t$ differs from $x,w$ by properness, from $z$ because a present $vz$ has color $2$, and from $v,y,u$ by bipartiteness. If $tu$ exists, $vwutv$ is a simple four-cycle through $v$. It cannot be rainbow, so $c(tu)$ is one of $4,a,b$; properness at $u$ excludes $a$, and at $t$ excludes $b$. Thus $c(tu)=4$. But then $utvxy$ is a four-edge simple path of distinct colors $4,b,1,2$ starting at high $u$, a contradiction. Therefore $tu$ is absent.

For any $s\in N(t)\setminus\{v\}$, we have $s\ne u$ because $tu$ is absent and $s\ne w,t$ by bipartiteness. The simple four-edge path $uwvts$, starting at high $u$, gives $c(ts)\in\{a,4\}$ (properness excludes $b$). If $s\ne y$, then $s\ne v$ by choice and $s\ne t,x,z$ by bipartiteness. Hence $stvxyz$ is a five-edge **simple** path, so $c(ts)\in\{1,2,3\}$, with $b$ excluded by properness at $t$. As $a\in\{1,2\}$, we get $c(ts)=a$. If $s=y$, use the simple four-cycle $vxytv$, not a path: it contains $v$ and thus cannot be rainbow. Its other colors are $1,2,b$; properness at $y$ excludes $2$ and at $t$ excludes $b$, giving $c(ts)=1$. If $a=2$, then $c(ts)=1$ contradicts $c(ts)\in\{2,4\}$. Thus $a=1$, and $c(ts)=1=a$. Therefore every neighbor of $t$ other than $v$ uses the same color $a$, and properness gives $d(t)\le2$. This contradicts minimum degree three. It is not necessary to assume $ty$ absent in B2.

## Disjoint groups and the strict deficit

For the set $H$ of all high vertices, fix each local choice $L(v)$ independently and write $B(v)=\{v\}\cup L(v)$. The centers are distinct and no center belongs to any $L(v)$, since those vertices have degree at most four. If two groups still shared a vertex, it would belong to both neighbor sets and would have two high neighbors, contrary to the local claim. Thus the groups are pairwise disjoint; no matching selection or fractional charging is required.

For each group, using degrees in the whole remaining graph,
$$
5|B(v)|-\sum_{x\in B(v)} d(x)
\ge 5(1+|L(v)|)-d(v)-4|L(v)|\ge 1.
$$
Every vertex outside the groups has degree at most five. Summing gives $2|E|\le5|V|-|H|$. If $H$ is nonempty this contradicts the average degree. If $H$ is empty, the average-degree assumption and the degree bound make the graph five-regular. That case was already excluded. This completes the proof.

\clearpage

## Relation to prior work and scope of verification

Halfpap's $P_5$ has **five edges and six vertices**, as stated in the notation paragraph on printed page 404 of the journal article. Theorem 1.5 gives an upper bound of $5n/2$ on the edges of an $n$-vertex graph admitting a proper coloring with no rainbow $P_5$, which forces the path when average degree is **strictly greater** than five in general graphs. The bound by itself is silent at equality. The degree-pairing method here follows Halfpap's framework. The key differences are the bipartite collision checks, the common-neighbor bound, and the resulting strict deficit.

Crawford, Sankar, Schildkraut and Spiro's Conjecture 4.3 likewise counts **edges**, and uses average degree **at least** the desired length in hypercube subgraphs. Thus the result above addresses the five-edge case of that conjecture, not a four-edge case and not other parameters. Crawford, King and Spiro already include the three- and four-edge hypercube cases. A review of these nearby works found no identical public proof; that review is not exhaustive and establishes no priority.

The mathematical proof is self-contained. The accompanying finite checks, if used, only test local configurations and are not premises. Any machine-verified scope is reported separately by the accompanying source and audit output.

1. A. Halfpap, *The rainbow Turán number of* $P_5$, Australasian J. Combin. 87(3) (2023), 403–422, [journal PDF](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p403.pdf), Theorem 1.5.
2. N. Crawford, M. Sankar, C. Schildkraut and S. Spiro, *Rainbow Trees in Hypercubes*, [arXiv:2508.14186](https://arxiv.org/abs/2508.14186), Conjecture 4.3.
3. N. Crawford, D. King and S. Spiro, *Rainbow Erdős–Sós Conjectures*, [arXiv:2502.00135](https://arxiv.org/abs/2502.00135), Theorem 6.

**License.** © 2026 thriller1982. This manuscript is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
