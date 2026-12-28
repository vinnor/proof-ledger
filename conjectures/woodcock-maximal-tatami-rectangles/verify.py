"""Exact checks for Woodcock's maximum-monomer tatami count.
Standard library only; default heights 3..10 in the all-width frontier test.
Run without Python's -O switch: the checks deliberately use assertions.
"""
from functools import cache

if not __debug__:
    raise RuntimeError("verification requires enabled assertions")
def transfers(r):
    ALL=(1<<r)-1
    @cache
    def nxt(H,V):
        must=((~(H|(H>>1)|V))&(ALL>>1))
        if (must&(must<<1)) or ((must|(must<<1))&H): return ()
        result=[]
        def rec(occ,newH,newV,m):
            free=ALL^occ
            if not free:
                result.append(((newH,newV),m));return
            b=free&-free
            rec(occ|b,newH,newV,m+1)
            rec(occ|b,newH|b,newV,m)
            if free&(b<<1):
                rec(occ|b|(b<<1),newH,newV|b,m)
        rec(H|must|(must<<1),0,must,0)
        return tuple(result)
    return nxt
def run(r,end):
    A=(1<<r)-1
    # virtual left boundary exempts all lattice vertices
    states={(0,A>>1):(0,1)}
    prev={}
    step=transfers(r)
    for c in range(1,end+1):
        out={}
        for k,(score,n) in states.items():
            for t,m in step(*k):
                v=score+m
                if t not in out or v>out[t][0]:out[t]=v,n
                elif v==out[t][0]:out[t]=v,n+out[t][1]
        states=out
        # all suffixes possible only if they have an outgoing edge to a next state,
        # or if this is the final column and the frontier horizontal mask is zero
        final=[(v,n) for (h,_),(v,n) in out.items() if not h]
        maxm=max(v for v,n in final); total=sum(n for v,n in final if v==maxm)
        yield c,maxm,total,states
def formula(r,c):
    from fractions import Fraction as F
    B=F(2)**(r-6)
    if r==c:return r*2**(r-1)
    if c>2*r+1:
        if r%2:return B*4*(r+3)**2
        if c%2:return B*(r+2)**2
        return B*4*(r+4)*(r+2)
    t=(3*r-c+4)*(c-r+2)
    if (r-c)%2==0:return B*4*t
    if r%2:
        if c==r+1:return B*(29*r+17)
        return B*4*(t+1)
    return B*(t+2*r-2*c-3)
def audit(r):
    prev={}
    for c,m,n,st in run(r,3*r+5):
        if c>=r:
            assert m==c+int(r%2==0 and c%2==1), (r,c,m)
            assert n==formula(r,c), (r,c,n,formula(r,c))
        now={t:(v-c,k) for t,(v,k) in st.items()}
        if prev.get(c%2)==now and c>=2*r+3:print(r,len(st),c,flush=True);return
        prev[c%2]=now
    raise RuntimeError(r)

def phase_table(r,c):
 from fractions import Fraction as F
 P=lambda k:F(2)**k
 h=r//2
 if r%2:S=[(h+2)*P(h-1)]*2;W=[P(h-1)]*2;U=[r-1,r-2]
 else:S=[(h+1)*P(h-2),(h+2)*P(h-1)];W=[P(h-2),P(h-1)];U=[r-2,r-1]
 phases=[0] if r%2==0 and c%2 else [0,1]
 def loss(u,v):
  a=U[u]+U[v]-c+1;assert a%2==0;j=a//2
  return W[u]*W[v]*((j+1)*(j+2)//2 if j>=0 else 0)
 n=0
 for p in phases:
  q=(p+c-1)%2;n+=S[p]*S[q]-loss(p,q)-loss((r+p)%2,(r+q)%2)
 if r%2 and c==r+1:n+=(5*h-1)*P(2*h-4)-P(r-2)
 return n

def max_boardsets(r,c):
 # independent of the signs/flip classification; column matching automaton
 step=transfers(r);A=(1<<r)-1;empty=A>>1
 @cache
 def best(j,h,v):
  if j==c:return 0 if not h else -100000
  return max((m+best(j+1,h2,v2) for (h2,v2),m in step(h,v)),default=-100000)
 boards=set()
 def visit(j,h,v,bits):
  if j==c:boards.add(bits);return
  target=best(j,h,v)
  for (h2,v2),m in step(h,v):
   if m+best(j+1,h2,v2)!=target:continue
   mask=0
   for i in range(r):
    # bit 2*(y*c+x) = horizontal edge, next bit = vertical edge
    if (h2>>i)&1:mask|=1<<(2*(i*c+j))
    if (v2>>i)&1:mask|=1<<(2*(i*c+j)+1)
   visit(j+1,h2,v2,bits|mask)
 visit(0,0,empty,0)
 return best(0,0,empty),boards

def flip_family(r,c,horizontal,phase):
 # Explicit geometric flips: build EVERY disjoint staircase subset without using
 # the max-length inequalities, canonical signs, symbolic counts or profile DP.
 H,W=(c,r) if horizontal else (r,c)
 def cell(x,y):
  if horizontal:x,y=y,x
  return y*c+x
 def edge(z,w):
  a,b=sorted((z,w))
  assert b-a in (1,c)
  return 1<<(2*a+int(b-a==c))
 base=0
 for x in range(W):
  for y in range(int(x%2==phase),H-1,2):base|=edge(cell(x,y),cell(x,y+1))
 bands=[]
 for right in (False,True):
  for bot in (False,True):
   par=(phase+H*bot)%2
   for length in range(1,min(H,W)):
    if horizontal and length>=r-1:continue
    if ((W-1-length if right else length)%2)!=par:continue
    cells=0
    def z(x,y):return cell(W-1-x if right else x,H-1-y if bot else y)
    for s in (length-1,length):
     for i in range(s+1):cells|=1<<z(i,s-i)
    delta=0
    for i in range(length):
     v=edge(z(i,length-1-i),z(i,length-i))
     u=edge(z(i,length-1-i),z(i+1,length-1-i))
     assert base&v and not base&u
     delta|=v|u
    bands.append((cells,delta))
 out=set()
 def rec(k,used,board):
  if k==len(bands):
   assert board not in out
   out.add(board);return
  rec(k+1,used,board)
  cells,delta=bands[k]
  if not cells&used:rec(k+1,used|cells,board^delta)
 rec(0,0,base)
 return out

def raw(r,c):
 # independent literal placement on the WHOLE board, with faces tested only at the end
 ALL=(1<<(r*c))-1;faces=[]
 for y in range(r-1):
  for x in range(c-1):
   z=y*c+x;faces.append(sum(1<<i for i in (2*z,2*z+1,2*(z+1)+1,2*(z+c))))
 mx=-1;out=set()
 def f(occ,edges,mon):
  nonlocal mx,out
  if occ==ALL:
   if mon>=mx and all(edges&face for face in faces):
    if mon>mx:mx=mon;out=set()
    out.add(edges)
   return
  z=((ALL^occ)&-(ALL^occ)).bit_length()-1;occ|=1<<z
  f(occ,edges,mon+1)
  if z%c<c-1 and not (occ>>(z+1)&1):f(occ|1<<(z+1),edges|1<<(2*z),mon)
  if z+c<r*c and not (occ>>(z+c)&1):f(occ|1<<(z+c),edges|1<<(2*z+1),mon)
 f(0,0,0);return mx,out

def main():
 import sys
 if len(sys.argv)>2:raise SystemExit("usage: verify.py [height >= 10]")
 H=int(sys.argv[1]) if len(sys.argv)>1 else 10
 if H<10:raise ValueError("cannot omit the default profile checks")
 for r,c in ((3,3),(3,4),(3,5),(4,4),(4,5)):assert raw(r,c)==max_boardsets(r,c)
 for r in range(3,8):
  for c in range(r+1,2*r+3):
   m,allboards=max_boardsets(r,c)
   assert m==c+int(r%2==0 and c%2==1)
   ps=[0] if r%2==0 and c%2 else [0,1]
   families=[flip_family(r,c,False,p) for p in ps]
   joint=set().union(*families)
   if r%2 and c==r+1:
    H0=flip_family(r,c,True,0)
    # The subtractions count vertical-family incidences, not necessarily distinct boards.
    assert sum(len(f.intersection(H0)) for f in families)==2**(r-2)
    joint.update(H0)
   assert joint==allboards,(r,c,len(joint),len(allboards))
   assert len(allboards)==formula(r,c)==phase_table(r,c)
 for r in range(3,121):
  for c in range(r+1,2*r+8):assert phase_table(r,c)==formula(r,c),(r,c)
 assert formula(3,4)==13 and formula(4,5)==7 and formula(5,6)==81
 # Rejection controls: contrast the correct objects with tempting alternatives.
 m34,b34=raw(3,4); m45,b45=raw(4,5); m33,b33=raw(3,3)
 assert (m34,len(b34))==(4,13) and (m34,len(b34))!=(12,1) # no-face all-monomer board
 assert (m45,len(b45))==(6,7) and m45!=5 # missing extra monomer in even/odd case
 def rotate_square(bits,n):
  out=0
  for z in range(n*n):
   x,y=z%n,z//n
   for vertical in (0,1):
    if bits>>(2*z+vertical)&1:
     v,w=(n-1-y,x),(n-1-y-vertical,x+1-vertical)
     i,j=sorted((v[1]*n+v[0],w[1]*n+w[0]));out|=1<<(2*i+int(j-i==n))
  return out
 def orbit(b,n):
  xs=[b]
  for _ in range(3):xs.append(rotate_square(xs[-1],n))
  assert rotate_square(xs[-1],n)==b
  return min(xs)
 assert m33==3 and len(b33)==12 and len({orbit(b,3) for b in b33})==3
 # Ordinary odd/even polynomial applied at the exceptional width gives 14, not 13.
 from fractions import Fraction
 r,c=3,4
 wrong=Fraction(2)**(r-4)*((3*r-c+4)*(c-r+2)+1)
 assert wrong==14 and wrong!=len(b34)
 for r in range(3,H+1):audit(r)
 print("PASS: raw placement, exact board sets, geometric flip families, piecewise arithmetic, all-width frontier repetition.")
if __name__=="__main__":main()
