"""Exact finite regression checks for the candidate's packing observation.
These checks do not replace its general proof or probabilistic estimates.
"""
from math import isqrt
def partitions(n, k, cap, low=0):
    if k==0:
        if n==0: yield ()
        return
    for a in range(low, min(cap,n//k)+1):
        for tail in partitions(n-a,k-1,cap,a):
            yield (a,)+tail
def pack(caps, sizes):
    caps=list(caps)
    for s in sizes:
        j=next((j for j,x in enumerate(caps) if x>=s),None)
        if j is None: return False
        caps[j]-=s
    return True
def sizes(n,L):
    if n==0: yield ()
    for i in range(2,min(n,L)+1):
        for tail in sizes(n-i,L):
            if not tail or i<=tail[0]: yield (i,)+tail
def require(condition, description):
    if not condition:
        raise ValueError(description)

count=0
nonempty_count=0
for d in range(1,41):
    m=isqrt(2*d-2)+1
    require((m-1)**2 < 2*d-1 <= m*m and m <= d, 'grid order')
    for L in range(1,d//m+1):
        for caps in partitions(d,m,m):
            for nonisolated in range(d-m*L+1):
                for groups in sizes(nonisolated,L):
                    require(pack(caps,groups), (d, L, caps, groups))
                    nonempty_count += bool(groups)
                    count+=1
# Negative control: an arbitrary capacity list can fail without sufficient isolates.
require(not pack((1,1),(2,)), 'oversize component control')
require(not pack((2,2),(2,2,2)), 'exhaustion control')
require(pack((2,3),(3,2)), 'positive nontrivial control')
require((count,nonempty_count)==(385429,325390), 'enumeration coverage')
print("[OK]", count, "capacity/group profiles;", nonempty_count, "nonempty; positive and negative controls passed")
