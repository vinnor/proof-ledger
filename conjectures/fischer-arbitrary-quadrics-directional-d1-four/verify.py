"""Finite exact witness check. Python 3, standard library only."""
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Run verify.py without -O: the exact checks require assertions.")

def times(f, g):
    h = {}
    for a, u in f.items():
        for b, v in g.items():
            m = tuple(x+y for x,y in zip(a,b))
            h[m] = h.get(m,0)+u*v
    return {m:t for m,t in h.items() if t}

def run(r,scale):
    # Exponents of x, y, and a formal variable representing sum(u_j^2)/scale.
    cores=[{(2,0,0):1,(1,1,0):1},{(0,2,0):1,(1,1,0):1},{(1,1,0):-1}]
    forms=[dict(f) for f in cores]
    for f in forms: f[0,0,1]=1
    def moment(k):
        # Coefficient of t^k in (sum_{i>=0} binom(2i,i)t^i)^r:
        # group the multiindices by the partition of k, independent of a Laplacian.
        def visit(rem, lo, parts):
            if not rem:
                if len(parts)>r: return 0
                assignments=comb(r,len(parts))*factorial(len(parts))
                for p in set(parts): assignments//=factorial(parts.count(p))
                return assignments*prod(comb(2*p,p) for p in parts)
            return sum(visit(rem-p,p,parts+[p]) for p in range(lo,rem+1))
        return Fraction(factorial(k)**2*visit(k,1,[]),scale**(2*k))
    def inner(f,g):
        return sum(v*g.get((i,j,k),0)*factorial(i)*factorial(j)*moment(k)
                   for (i,j,k),v in f.items())
    h=times(times(forms[0],forms[1]),forms[2])
    gram=[[inner(f,g) for g in forms] for f in forms]
    per=sum(prod(gram[i][j] for i,j in enumerate(p)) for p in permutations(range(3)))
    return inner(h,h),per

if __name__=='__main__':
    n,p=run(131072,64)
    assert (n,p)==(Fraction(6611503619,4096),1614226)
    assert n-p==Fraction(-366077,4096)
    assert run(1,1)[0] > run(1,1)[1]
    print('Exact directional gap:',n-p)
