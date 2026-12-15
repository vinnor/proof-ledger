"""13-label exact certificate. Python 3.12+, stdlib.
The two planar traces are checked by rational vertical decomposition,
including edges, vertices and unbounded cells. Mixed points are handled
by the projection bounds and slope inequalities in paper.tex.
"""
from fractions import Fraction as F
from itertools import combinations

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def code(s):
    return {frozenset(w) for w in s.split()}

def strings(C):
    return sorted("".join(sorted(w)) for w in C)

# a*x + b*y <= c.
def box(x0,x1,y0,y1):
    return [(-1,0,-x0),(1,0,x1),(0,-1,-y0),(0,1,y1)]

def vertices(rows):
    # All finite vertices of a bounded nonempty intersection in R^2.
    out = set()
    for (a,b,c),(d,e,f) in combinations(rows,2):
        det = a*e-b*d
        if det:
            p = F(c*e-b*f,det), F(a*f-c*d,det)
            if contains(rows, *p):
                out.add(p)
    return out

def contains(rows, x, y):
    return all(a*x+b*y<=c for a,b,c in rows)

def sample(values):
    values = sorted(set(values))
    if not values:
        yield F(0)
        return
    yield values[0]-1
    for x,y in zip(values,values[1:]):
        yield x
        yield (x+y)/2
    yield values[-1]
    yield values[-1]+1

def planar(table):
    lines = set(r for shape in table.values() for r in shape)
    critical = {F(c,a) for a,b,c in lines if b==0}
    for (a,b,c),(d,e,f) in combinations(lines,2):
        det = a*e-b*d
        if det:
            critical.add(F(c*e-b*f,det))
    found = set()
    for x in sample(critical):
        for y in sample((c-a*x)/b for a,b,c in lines if b):
            found.add(frozenset(i for i,q in table.items() if contains(q,x,y)))
    return found

X0 = [(-1,0,0),(0,-1,0),(-5,-2,-10),(2,1,6)]
Y0 = [(b,a,c) for a,b,c in X0]
K = X0+Y0
G1 = box(0,2,0,4)+[(-1,1,3),(3,-1,3)]
base = dict(A=box(0,8,0,0), B=box(0,0,0,6), C=box(8,8,0,0),
            G=box(6,8,0,0), H=[(-1,0,0),(0,-1,0),(1,1,2)],
            M=box(3,5,0,0), N=box(0,0,3,5), X=X0, Y=Y0, Z=K)
wing = dict(A=box(0,0,0,0), C=box(0,1,0,4), D=box(0,11,3,4), G=G1,
            X=box(2,3,3,4), P=box(3,5,3,4), Z=box(5,6,3,4),
            Q=box(6,10,3,4), Y=box(10,11,3,4))
Arow = code("ABH AH AHX AX AXM AM AMY AY AYG AG ACG")
Brow = code("ABH BH BHY BY BYN BN BNX BX")
Crow = code("ACG CG CDG CD")
Drow = code("CD CDG DG DGX DX DXP DP DPZ DZ DZQ DQ DQY DY")
base_expected = Arow|Brow|code("H X Y XYZ")|{frozenset()}
wing_expected = Crow|Drow|code("G")|{frozenset()}
expected = base_expected|wing_expected|code("Z")
pre = planar(base)|planar(wing)|code("G X Y Z")
require(planar(base)==base_expected, strings(planar(base)^base_expected))
require(planar(wing)==wing_expected, strings(planar(wing)^wing_expected))
require(pre==expected and max(map(len,pre))==3, strings(pre^expected))
require(len(set().union(*pre))==13, "label count")
require(vertices(X0)=={(2,0),(3,0),(0,5),(0,6)}, "base X")
require(vertices(Y0)=={(0,2),(0,3),(5,0),(6,0)}, "base Y")
require(vertices(K) and all(x<6 for x,y in vertices(K)), "base center")
require(all(8-x<=2 for x,y in vertices(base["G"])), "base guard")
require(all(u<=2 for u,v in vertices(G1)), "wing guard bound")
for label in "XYZ":
    b = min(8-x for x,y in vertices(base[label]))
    w = min(u for u,v in vertices(wing[label]))
    require(min(b,w)>=2 and max(b,w)>2, ("mixed separation", label))
require(vertices(G1)=={(0,0),(1,0),(2,3),(2,4),(1,4),(0,3)}, "wing guard")
for label in "XYZ":
    require(all(v>=3 for u,v in vertices(wing[label])), "wing domain")
ranges = [(min(u/v for u,v in vertices(wing[i])),
           max(u/v for u,v in vertices(wing[i]))) for i in "XZY"]
require(all(a[1]<b[0] for a,b in zip(ranges,ranges[1:])), ranges)

post = pre | code("AC")
require(len(post)==len(pre)+1 and frozenset("ACG") in pre, "added face")
for i, row in zip("ABCD", [Arow|code("AC"), Brow, Crow|code("AC"), Drow]):
    require({w for w in post if i in w}==row, i)
require({w for w in post if len(w & set("XYZ"))>=2}==code("XYZ"), "sunflower")
require(code("AC CD AG BX DG DY ABH")<=post, "witness words")

def path_ok(C, i, chain):
    if frozenset(i) in C:
        return False
    link = {w-{i} for w in C if i in w}
    return {x for x in link if len(x)==2} == {
        frozenset(pair) for pair in zip(chain,chain[1:])
    } and set().union(*link)==set(chain)

for i,chain in [("A","BHXMYGC"), ("B","AHYNX"), ("C","AGD"), ("D","CGXPZQY")]:
    require(path_ok(post,i,chain), (i, chain))
require(not path_ok(post|code("A"), "A","BHXMYGC"), "singleton control")
require(not path_ok(post|code("DXQ"), "D","CGXPZQY"), "shortcut control")
require(not path_ok(post, "B","AHXNY"), "order control")
require(not code("AC")<=pre, "no pre-addition bridge")
print("labels 13; words",len(pre),"->",len(post),"; maximum size",max(map(len,post)))
print("Both complete planar traces, slope separation, links and negative controls PASS")
