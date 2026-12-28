"""Verify the relay residue and small unrestricted online/fixed-word extrema."""
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
def paths(*P):
 return {tuple(sorted((x,y))) for p in P for x,y in zip(p,p[1:])}
def cycle(a):return a+a[:1]
def family(d):
 D=list(range(d)); full=[2]*d
 yield "cycle",paths(cycle(D)),full
 # T=0 B=2: two cycles with one common vertex
 for p in range(3,d):
  A=D[:p];B=[0]+D[p:]
  if len(B)>=3:yield "bouquet",paths(cycle(A),cycle(B)),full
 # two cycles joined by a nontrivial path; endpoints degree 3
 for a in range(3,d-2):
  for b in range(3,d-a+1):
   A=D[:a];B=D[-b:];P=[A[0]]+D[a:d-b]+[B[0]]
   yield "dumbbell",paths(cycle(A),P,cycle(B)),full
 # three internally disjoint paths between 0,1, at most one direct edge
 for a in range(d-1):
  for b in range(d-1-a):
   c=d-2-a-b
   if min(a,b,c)<0 or (a,b,c).count(0)>1:continue
   yield "theta",paths([0]+D[2:2+a]+[1],[0]+D[2+a:2+a+b]+[1],[0]+D[2+a+b:]+[1]),full
 # T=B=1: marked vertex on cycle, or cycle and a pendant path to the mark
 yield "marked cycle",paths(cycle(D)),[1]+full[1:]
 for a in range(3,d):
  yield "lollipop",paths(cycle(D[:a]),[0]+D[a:]),full[:-1]+[1]
 # T=2 B=0
 yield "isolated empty",paths(cycle(D[:-1])),full[:-1]+[0]
 yield "path",paths(D),[1]+full[1:-1]+[1]
 if d>=5:yield "isolated bad edge",paths(cycle(D[:-2]),D[-2:]),full[:-2]+[1,1]
def graphs():
 for d in range(6,21):
  for name,F,h in family(d):
   bad=[i for i,k in enumerate(h) if k<2]; good=set(range(d))-set(bad)
   f=[set() for _ in h]
   for i,j in F:f[i].add(j);f[j].add(i)
   blocks=[];U=good.copy()
   while U:
    start=U.pop();S={start};Q=[start]
    for x in Q:
     far=U-({x}|f[x]|set().union(*(f[z] for z in f[x])))
     Q.extend(far);S.update(far);U-=far
    blocks.append(S)
   if len(blocks)<=1:continue
   for typ in product(range(3),repeat=len(blocks)):
    if len(set(typ))<2:continue
    for tags in product(*(list(combinations(range(3),h[i])) for i in bad)):
     N=[set() for _ in h]
     for S,t in zip(blocks,typ):
      for i in S:N[i]={0,1,2}-{t}
     for i,A in zip(bad,tags):N[i]=set(A)
     n=d+4;v=d;R=[d+1,d+2,d+3]
     adj=[set() for _ in range(n)]
     def edge(i,j):adj[i].add(j);adj[j].add(i)
     for i in range(d):
      edge(i,v)
      for j in range(i):
       if j not in f[i]:edge(i,j)
      for r in N[i]:edge(i,R[r])
     edge(R[0],R[1]);edge(R[1],R[2])
     if min(map(len,adj))<=4:continue
     yield name,d,adj
def reductions(adj,d):
 n=len(adj);Q=d+2
 for x,nb in enumerate(adj):
  nb=sorted(nb);z=len(nb)
  missing=sum(v not in adj[u] for u,v in combinations(nb,2))
  if missing>=z:return 'torso'
  # small local clique early-ending branch and bound
  weights=[Q-len(nei) for nei in adj]
  def poss(rem,goal):
   if goal<=0:return True
   if sum(max(0, weights[a]) for a in rem)<goal:return False
   return any(poss([x for x in rem[i+1:] if x in adj[a]],goal-weights[a]) for i,a in enumerate(rem))
  if poss(nb,z):return 'clique'
 for x,nb in enumerate(adj):
  for y in nb:
   if len(nb|adj[y])==n:return 'connected dominating edge'
 return 'none'

def require(ok, message):
    if not ok:
        raise ValueError(message)


def small_value(n, edges, k, guards):
    """Two exact tests on tiny graphs. No assumption of online = fixed-word."""
    near = [{i} for i in range(n)]
    for u, v in edges:
        near[u].add(v)
        near[v].add(u)
    move = [row.copy() for row in near]
    for _ in range(k - 1):
        move = [set().union(*(near[z] for z in row)) for row in move]
    states = list(combinations_with_replacement(range(n), guards))
    initial = [i for i, s in enumerate(states)
               if len(set().union(*(move[z] for z in s))) == n]
    moves = []
    for s in states:
        by_request = [0] * n
        for j, t in enumerate(states):
            if any(all(y in move[x] for x, y in zip(s, p))
                   for p in set(permutations(t))):
                for y in set(t):
                    by_request[y] |= 1 << j
        moves.append(by_request)
    # Online strategy is a greatest closed family, not one path for each word.
    live = (1 << len(states)) - 1
    while True:
        next_live = sum(1 << i for i, row in enumerate(moves)
                        if all(dest & live for dest in row))
        if next_live == live:
            break
        live = next_live
    online = any(live & (1 << i) for i in initial)
    # For a fixed start, the subset construction tracks every possible response
    # to one common prefix. A reachable empty subset is precisely a failed word.
    def universal(start):
        seen = {1 << start}
        todo = [1 << start]
        while todo:
            current = todo.pop()
            for a in range(n):
                dest = 0
                for i in range(len(states)):
                    if current & (1 << i):
                        dest |= moves[i][a]
                if not dest:
                    return False
                if dest not in seen:
                    seen.add(dest)
                    todo.append(dest)
        return True
    return bool(online), any(universal(i) for i in initial)


def extremum(n, k):
    t = (n + k) // (k + 1)
    top = n if t == 1 else n - t + (2 if k == 1 else 1)
    return top * (top - 1) // 2 - int(k == 1 and t >= 2)


def controls():
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for k in (1, 2, 3):
            t = (n + k) // (k + 1)
            maxima = [-1, -1]
            for mask in range(1 << len(pairs)):
                edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
                win = small_value(n, edges, k, t)
                lower = [False, False]
                if t > 1:
                    lower = small_value(n, edges, k, t - 1)
                for j in range(2):
                    if win[j] and not lower[j]:
                        maxima[j] = max(maxima[j], len(edges))
            require(maxima == [extremum(n, k)] * 2, (n, k, maxima))
    # One guard cannot answer the consecutive endpoints of the three-vertex
    # path at radius one; both readings accept one at radius two.
    path = [(0, 1), (1, 2)]
    require(small_value(3, path, 1, 1) == (False, False), "radius-one rejection")
    require(small_value(3, path, 2, 1) == (True, True), "radius-two acceptance")
    require(small_value(3, [(0, 1)], 2, 1) == (False, False), "isolate cannot be crossed")
    require(small_value(3, [(0, 1)], 2, 2) == (True, True), "separate guards suffice")


def main():
    counts = Counter()
    degrees = Counter()
    for name, d, adj in graphs():
        certificate = reductions(adj, d)
        require(certificate != "none", (name, d, adj))
        counts[certificate] += 1
        degrees[d] += 1
    require(counts == {"torso": 1948, "clique": 248}, counts)
    require(degrees == {6: 1082, 7: 1018, 8: 96}, degrees)
    controls()
    print("2196 residue instances: 1948 neighborhood completions, 248 cliques.")
    print("12 small extremum cells passed under both rules; rejection controls passed.")


if __name__ == "__main__":
    main()
