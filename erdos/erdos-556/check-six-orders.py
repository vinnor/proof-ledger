"""Erdos 556, Appendix F, SIX section 4. Python 3.10+.
Output: (h,w,d), instances, failed instances, uncovered pairs.
Left labels 0..h-1, right labels h..2h-1. The original path is
0,h,1,h+1,...,h-1,2h-1. Reversing an order permits starting on the left.
An order with one absent edge can certify only that edge as the one
to subdivide. An intact order certifies every edge it traverses.
"""
from itertools import permutations,combinations
def verify(h,w,d):
    bit=lambda i,j:1<<(i*h+j)
    fixed=sum(bit(i,i) for i in range(h))+sum(bit(i+1,i) for i in range(h-1))
    allpairs=(1<<(h*h))-1
    free=[1<<i for i in range(h*h) if not (1<<i)&fixed]
    ends=[0,2*h-1]
    paths={}
    for a in permutations(range(h)):
        for b in permutations(range(h)):
            mask=sum(bit(i,j) for i,j in zip(a,b))+sum(bit(i,j) for i,j in zip(a[1:],b))
            paths.setdefault((a[0],b[-1]+h),[]).append(mask)
    n=bad=uncovered=0
    for extra in combinations(range(1,2*h-1),d-2):
        X=set(ends+list(extra))
        orders=[p for (i,j),ps in paths.items() if i in X and j in X for p in ps]
        for gaps in combinations(free,w):
            n+=1
            missing=sum(gaps)
            need=allpairs^fixed
            for path in orders:
                defects=path&missing
                if not defects: need &= ~path
                elif not defects&(defects-1): need &= ~defects
                if not need:break
            bad+=bool(need)
            uncovered+=need.bit_count()
    print((h,w,d),n,bad,uncovered)
    return n,bad,uncovered

tests={(5,3,7):31360,(5,2,4):3360,(5,0,3):8,(4,1,4):135,(4,2,6):540,(3,1,5):16}
rows=[(5,0,10),(5,1,9),(3,0,6),(4,1,7),(5,2,8),(3,1,5),(4,2,6),(5,3,7),(4,1,4),(5,2,4),(5,0,3)]
if __name__=="__main__":
    for h,w,d in rows:
        if not any(H==h and W>=w and D<=d for H,W,D in tests):
            raise ValueError((h,w,d))
    for row,n in tests.items():
        if verify(*row)!=(n,0,0): raise ValueError(row)
    if verify(3,1,3)!=(16,2,4): raise ValueError("negative control")
