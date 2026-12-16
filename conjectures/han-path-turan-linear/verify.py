"""Exact controls for Han–Chen Question 5.1; standard library only.

Run: python3 verify.py. These checks test formulas, not the infinite argument.
"""
from itertools import combinations, permutations, product
from math import comb, perm


def require(condition):
    if not condition:
        raise ValueError('failed finite path-count control')


def F(n, k, r):
    return sum(comb(2*r-j+1, j)*perm(k, 2*r-j)*perm(n-k, j)
               for j in range(r+1))


def words(r):
    """Check the two surviving block languages by brute force. 1 means core."""
    a = b = 0
    for blocks in product(("01", "10", "00"), repeat=r):
        if any(x[-1]+y[0] == "00" for x,y in zip(blocks, blocks[1:])):
            continue
        if "00" in blocks:
            i = blocks.index("00")
            require(blocks == ("01",)*i + ("00",) + ("10",)*(r-i-1))
            b += 1
        else:
            i = blocks.count("01")
            require(blocks == ("01",)*i + ("10",)*(r-i))
            a += 1
    require((a,b) == (r+1,r))
    require(r*(r+1) > 2*r+2)


def increments(r):
    for n in [2*r+1, 4*r+10, 100*r**2, 10**10]:
        for u in [r-1, r, 2*r, min(n-1,1000)]:
            val = 0
            for j in range(r+1):
                m = 2*r-j
                z = m*perm(u,m-1)*perm(n-u-1,j)
                if j:
                    z -= j*perm(u,m)*perm(n-u-1,j-1)
                val += comb(m+1,j)*z
            require(F(n,u+1,r)-F(n,u,r) == val)
            if n >= u+r and u >= r:
                require(F(n+1,u,r)*n > F(n,u,r)*(n+1))


def six():
    """All 32768 labeled six-vertex graphs, fixed 3+3 cut, r=3."""
    pairs = list(combinations(range(6), 2))
    bits = {e: 1 << i for i,e in enumerate(pairs)}
    bits.update({(y,x): bits[x,y] for x,y in pairs})
    core = range(3)
    outer = range(3,6)
    size = 1 << len(pairs)
    good, single, total = ([0]*size for _ in range(3))
    for p in permutations(range(6)):
        mask = sum(bits[x,y] for x,y in zip(p,p[1:]))
        total[mask] += 1
        if any(max(p[i:i+2]) < 3 for i in (0,2,4)):
            continue
        if any(min(p[i:i+2]) >= 3 for i in (1,3)):
            continue
        good[mask] += 1
        if any(min(p[i:i+2]) >= 3 for i in (0,2,4)):
            single[mask] += 1
    # Count these path classes inside each edge superset by subset summation.
    for i in range(len(pairs)):
        bit = 1 << i
        for m in range(size):
            if m & bit:
                for f in (good,single,total):
                    f[m] += f[m^bit]
    cross = [(i,j) for i in core for j in outer]
    internal = list(combinations(outer,2))
    split = sum(bits[x,y] for x,y in pairs if x < 3)
    require(total[split] == F(6,3,3))
    require(all(total[split^bits[x,y]] < total[split] for x,y in pairs if x < 3))
    require(total[-1] > total[split])  # below threshold; K6 avoids P8
    strict_loss = positive_single = 0
    for m in range(size):
        dh = {i: sum(bool(m & bits[i,j]) for j in outer) for i in core}
        dl = {j: sum(bool(m & bits[i,j]) for i in core) for j in outer}
        a = sum(dh.values())
        b = sum(bool(m & bits[x,y]) for x,y in internal)
        loss = a*sum(dh[i]*dl[j] for i,j in cross if not (m & bits[i,j]))
        require(good[m] <= 4*a**3 + 6*b*a**2 - loss)
        strict_loss += loss > 0
        ex = sum(bool(m & bits[x,y]) for x,y in internal if dl[x] and dl[y])
        require(single[m] <= (6*ex+2*(b-ex))*a**2)
        positive_single += single[m] > 0
    # With a 3+3 cut a surviving D needs 4 exterior vertices, impossible.
    require(strict_loss and positive_single == 0)
    return strict_loss


def rooted():
    """All five-vertex exteriors, every nonempty attachment set X."""
    n = 5
    pairs = list(combinations(range(n),2))
    count = fail = 0
    for m in range(1 << len(pairs)):
        edges = [(a,b) for i,(a,b) in enumerate(pairs) if m >> i & 1]
        adj = [set() for _ in range(n)]
        for a,b in edges:
            adj[a].add(b)
            adj[b].add(a)

        def depth(v,used):
            return 1+max((depth(w,used|{w}) for w in adj[v]-used),default=0)

        lengths = [depth(v,{v}) for v in range(n)]
        for mask in range(1,1 << n):
            X = {i for i in range(n) if mask >> i & 1}
            seen = set(X)
            for _ in range(n):
                seen |= set().union(*(adj[v] for v in seen))
            if len(seen) < n:
                continue
            ex = sum(a in X and b in X for a,b in edges)
            for d in range(3):
                if max(lengths[x] for x in X) <= 2*d+1:
                    require(ex <= d*len(X) and len(edges) <= 2*d*n)
                    count += 1
                else:
                    fail += 1
    require(fail and count)
    return count


def single_examples():
    """Positive interior and endpoint D; negative non-X interior."""
    # r=3, core {0,1}, X={2,3,4,5}, exterior 6 has no core links.
    edges = {tuple(sorted(e)) for e in product([0,1],[2,3,4,5])}
    edges.update([(2,3),(4,6)])
    counts = [0,0,0]
    for p in permutations(range(7),6):
        if any(tuple(sorted(e)) not in edges for e in zip(p,p[1:])):
            continue
        if any(min(p[i:i+2]) >= 2 for i in (1,3)):
            continue
        j, = [i//2 for i in (0,2,4) if min(p[i:i+2]) >= 2]
        if 6 in p:
            require(j != 1 and (p[0]==6 or p[-1]==6))
            counts[1] += 1
        elif j == 1:
            counts[0] += 1
        else:
            counts[2] += 1
    require(min(counts)>0 and sum(counts) <= (6+2)*8**2)
    return counts



# A separate enumeration by path extension, with two different cuts.
def cut_tests():
    # r=3. Build actual simple paths by extension, not subset summation.
    # Also measure the invalid first transition on tuples WITH replacement.
    pairs = list(combinations(range(6), 2))
    bins = [0]*8
    tests = 0
    for k in (2,3):
        C, U = set(range(k)), set(range(k,6))
        for mask in range(1<<len(pairs)):
            adj = [set() for _ in range(6)]
            for i,(x,y) in enumerate(pairs):
                if mask>>i & 1:
                    adj[x].add(y)
                    adj[y].add(x)
            X = {x for x in U if adj[x]&C}
            a = sum(len(adj[x]&C) for x in U)
            e = sum(len(adj[x]&U) for x in U)//2
            ex = sum(len(adj[x]&X) for x in X)//2
            deg = max(len(adj[x]&U) for x in U)
            m = mask.bit_count()
            loss = a * sum(len(adj[x]&C)*len(adj[y]&U)
                           for x in U for y in C-adj[x])
            good = 0
            counts = [0]*8
            stack = [(x,) for x in range(6)]
            while stack:
                p = stack.pop()
                if len(p)<6:
                    stack.extend(p+(x,) for x in adj[p[-1]] if x not in p)
                    continue
                q = [int(x in C) for x in p]
                d = [i for i in (0,2,4) if q[i]+q[i+1]==0]
                cc = any(q[i]+q[i+1]==2 for i in (0,2,4))
                tr = [i for i in (1,3) if q[i]+q[i+1]==0]
                good += not cc and not tr
                if not d:
                    j = int(bool(tr))
                elif len(d)>=2:
                    j = 2
                elif cc:
                    j = 3
                elif tr:
                    j = 4 if any(abs(i-d[0])==1 for i in tr) else 5
                else:
                    outside = set(p[d[0]:d[0]+2])-X
                    j = 6 if not outside else 7
                    if outside:
                        require(len(outside)==1 and outside <= {p[0],p[-1]})
                        require(d[0]!=2)
                counts[j]+=1
            require(good <= 4*a**3 + 6*e*a*a - loss)
            # Explicit union bounds in terms of m=e(G) rather than tn.
            require(counts[1] <= 2*(2*e)*k*k*(2*m))
            require(counts[2] <= 3*(2*e)**2*(2*m))
            require(counts[3] <= 6*(2*e)*k*k*(2*m))
            require(counts[4] <= 4*(2*e)*deg*k*(2*m))
            require(counts[5] <= 2*(2*e)**2*k*k)
            require(counts[6] <= 6*ex*a*a and counts[7] <= 2*(e-ex)*a*a)
            for i,b in enumerate(counts):
                bins[i]+=b
            tests+=1
    require(min(bins)>0)
    return tests,bins

def replacement():
    # Each edge triple is ordered and independently sampled from the same cut.
    # Wrong variant: handling two transition failures as disjoint double-counts.
    full=list(product(range(3),range(3,6)))
    overlaps=positive=0
    for mask in range(1<<len(full)):
        cross={p for i,p in enumerate(full) if mask>>i & 1}
        one=both=0
        for (_,x),(y,z),(w,_) in product(cross,repeat=3):
            if (y,x) not in cross:
                one+=1
                both+=(w,z) not in cross
        missing=sum(sum(x==b for a,b in cross)*sum(y==a for a,b in cross)
                    for y,x in set(full)-cross)
        require(one==len(cross)*missing)
        positive+=one>0
        overlaps+=both>0
    require(0<overlaps<=positive)
    return positive,overlaps

def split(n,k,r):
    # Extend each partial ordered path by an unused legal vertex.
    dp={(0,0,False):1}
    for _ in range(2*r):
        nxt={}
        for (c,u,low),s in dp.items():
            if c<k:
                i=(c+1,u,False)
                nxt[i]=nxt.get(i,0)+s*(k-c)
            if not low and u<n-k:
                i=(c,u+1,True)
                nxt[i]=nxt.get(i,0)+s*(n-k-u)
        dp=nxt
    result=sum(dp.values())
    require(result==sum(comb(h+1,2*r-h)*perm(k,h)*perm(n-k,2*r-h))
                       for h in range(r,min(2*r,k)+1))
    return result

def scale_tests():
    tests=0
    for r in range(3,14):
        for t in range(r,3*r+1):
            q=2*t+1
            require(perm(q,2*r)>split(q,t,r))  # K_q avoids P_(q+1)
            for m in range(t+r,4*t+1):
                require((m+1)*split(m,t,r)<m*split(m+1,t,r))
                tests+=1
        for s in (10**4,10**7):
            t=s*s
            n=s*t
            for d in (1,s):
                diff=split(n,t,r)-split(n,t-d,r)
                base=d*n*(n*t)**(r-1)
                require(diff>(2*r+2)*base)
                require(100*abs(diff-r*(r+1)*base)<r*(r+1)*base)
    require(2*3==2*2+2)  # r=2 would lose the strict gap
    return tests

def attachment_tests():
    # t=3, d=1. Only the exceptional core vertex 1 is joined to 2.
    # Common neighbors of 0,1 exist but vertices on the old path are unusable.
    def graph(extra):
        edges={(2,3),(3,4),(4,5),(1,2)}
        edges.update(product((0,1),set(range(6,6+extra))))
        return {v:{x for x in range(6+extra) if (x,v) in edges or (v,x) in edges}
                for v in range(6+extra)}
    def longest(adj,p):
        return max((longest(adj,p+(x,)) for x in adj[p[-1]]-set(p)),default=len(p))
    A=graph(2)
    require(longest(A,(5,4,3,2,1))==8)
    require(0 not in A[2])  # 2-0 is not an edge; wrong prescribed hub
    B=graph(1)
    require(longest(B,(5,4,3,2,1))==7)  # only one fresh vertex
    # d=0: a triangle in a separate component cannot be ruled out just
    # by the absence of nontrivial paths from an isolated attachment.
    E={0:set(),1:{2,3},2:{1,3},3:{1,2}}
    require(longest(E,(0,))==1 and sum(map(len,E.values()))>0)


if __name__ == "__main__":
    for r in range(3, 11):
        words(r)
        increments(r)
    print("Block languages and forward differences, r=3..10: OK")
    require(six() == 29568)
    require(rooted() == 29031)
    require(single_examples() == [8, 24, 16])
    print("Six-vertex graphs: 32768; positive losses: 29568")
    print("Rooted controls: 29031; single-block examples: 8, 24, 16")
    require(scale_tests() == 8767)
    require(replacement() == (462, 318))
    tests, bins = cut_tests()
    require(tests == 65536 and bins == [147456, 147456, 147456, 442368,
                                      344064, 98304, 122880, 24576])
    attachment_tests()
    print("Split density comparisons: 8767; first loss / overlaps: 462 / 318")
    print("Graph-cut cases:", tests, "class totals:", bins)
    print("Attachment controls: OK")
