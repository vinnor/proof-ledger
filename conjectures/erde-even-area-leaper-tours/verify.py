"""Exact finite replay of the two-elbow construction (Python 3, standard library).
Constructs the annulus and checks ports, not the arbitrary-height filler theorem.
Run without -O: assertions are certificate checks, not optional debug output.
"""
if not __debug__:
 raise SystemExit("Refusing to run with assertions disabled.")
from math import gcd

def edge(a,b):return (a,b) if a<b else (b,a)
def shift(E,f):return {edge(f(*a),f(*b)) for a,b in E}
def advance(x,h,s):return x//s*s+(x+h)%s
def elbow(r,t):
 s=r+t;R=r*s
 def d(x,h):return s-abs(advance(x,h,s)-x)
 def E(a,b):return a-d(b,-r),advance(b,-r,s)
 def N(a,b):return advance(a,r,s),b+d(a,r)
 def Ei(a,b):return a+d(b,r),advance(b,r,s)
 def Ni(a,b):return advance(a,-r,s),b-d(a,-r)
 def inside(v):return 0<=v[0]<R and 0<=v[1]<R
 def orig(v):a,b=v;return R-1-a,b
 edges=set();processed=set();tracks=[]
 # Explicit forward decomposition from all entering rays in the finite box.
 for a in range(R):
  for b in range(R):
   v=(a,b);w=E(a,b);prev=Ni(*w)
   if inside(prev):continue
   pickN=not inside(w)
   z=v;n=0
   while inside(z):
    assert z not in processed;processed.add(z);n+=1
    u=N(*z);zz=Ei(*u)
    dest=u if pickN else E(*z)
    assert inside(dest) or (pickN and dest[1]>=R)
    edges.add(edge(orig(z),orig(dest)))
    if not inside(zz):assert pickN==(u[1]>=R)
    z=zz
   tracks.append(n)
 for a in range(R):
  for b in range(R):
   w=Ei(a,b)
   if w[0]>=R:edges.add(edge(orig(w),orig((a,b))))
 assert len(processed)==R*R
 return edges

def channel(s,p,n,h,rule):
 # local tangent 0..n-1 (n multiple of s), forward normal y.
 def d(x,sg):return s-abs(advance(x,sg,s)-x)
 # X_plus, X_minus full infinite-plane maps. Conflict orbit finite.
 def orbitmin(x,y):
  u,v=x,y;lo=y
  for _ in range(s):
   v+=d(u,p);u=advance(u,p,s)
   v-=d(u,p);u=advance(u,p,s)
   lo=min(lo,v)
  assert (u,v)==(x,y)
  return lo
 edges=set()
 for x in range(n):
  for y in range(-s,h):
   sg=rule(orbitmin(x,y))
   z=(advance(x,sg,s),y+d(x,sg))
   if y<h and z[1]>=0:edges.add(edge((x,y),z))
 return edges

def build(p,q,r,C,h):
 t=p+q-r;s=p+q;P=p*p+q*q;R=r*s;W=2*R+C;H=2*R+h
 el=elbow(r,t);left=shift(el,lambda x,y:(R-1-x,y));right=shift(el,lambda x,y:(R+C+x,y))
 middle=shift(channel(s,p,R,C,lambda m: r if m<C//2 else -r),lambda i,n:(R+n,i))
 bottom=left|right|middle
 E=bottom|shift(bottom,lambda x,y:(x,H-1-y))
 for off,sg in [(0,r),(R+C,-r)]:
  def rule(m):return sg if m<h//4 else -p if m<3*h//4 else -sg
  E|=shift(channel(s,p,R,h,rule),lambda i,n:(off+i,R+n))
 inside=lambda x,y:0<=x<W and 0<=y<H and not(R<=x<R+C and R<=y<R+h)
 E={e for e in E if all(inside(*v)for v in e)}
 def validate():
  ad={}
  for a,b in E:
   assert sorted((abs(a[0]-b[0]),abs(a[1]-b[1])))==[p,q] and inside(*a) and inside(*b)
   ad.setdefault(a,[]).append(b);ad.setdefault(b,[]).append(a)
  assert len(ad)==W*H-C*h and all(len(i)==2 for i in ad.values())
  ids={}
  for z in ad:
   if z in ids:continue
   a=z;b=None
   while a not in ids:
    ids[a]=z;l=ad[a];b,a=a,(l[1] if l[0]==b else l[0])
   assert a==z
  return ids
 # Negative controls: reject missing and non-leaper edges, restoring before replay.
 bad=next(iter(E))
 E.remove(bad)
 try:validate()
 except AssertionError:pass
 else:raise RuntimeError("missing-edge control was accepted")
 E.add(bad)
 bad=edge((0,0),(1,0))
 assert bad not in E
 E.add(bad)
 try:validate()
 except AssertionError:pass
 else:raise RuntimeError("illegal-step control was accepted")
 E.remove(bad)
 ids=validate();par={v:v for v in set(ids.values())}
 def root(v):
  while v!=par[v]:par[v]=par[par[v]];v=par[v]
  return v
 def connect(a,b,c,d):
  ab=edge(a,b);cd=edge(c,d);ac=edge(a,c);bd=edge(b,d)
  assert ab in E and cd in E
  u,v=root(ids[a]),root(ids[c])
  if u!=v:
   assert ac not in E and bd not in E
   E.remove(ab);E.remove(cd);E.add(ac);E.add(bd);par[u]=v
 y0=R+h//2-3*(P+q)
 for off in [0,R+C]:
  for lane in range(r):
   X=off+lane*s
   for y in range(y0,y0+P):
    a,b=(X+p,y),(X,y+q);c,d=(X+2*p,y+q),(X+p,y+2*q)
    connect(a,b,c,d)
  for lane in range(r-1):
   X=off+lane*s;y=y0+P+3*q
   a,b=(X+2*p,y),(X+p,y+q);c,d=(X+s+p,y+p),(X+s,y+p+q)
   connect(a,b,c,d)
 assert len(set(validate().values()))==1
 # Verify all possible positions u,v for the first strip join of both hole bands.
 y0=R+h//2
 for u in range(max(p,q-p),q):
  for v in range(p,2*p):
   a,b=(R+u-q,y0+v-p),(R+u-q-p,y0+v-p+q)
   c,d=(R+u,y0+v),(R+u-p,y0+v+q)
   assert edge(a,b) in E and inside(*a) and inside(*b) and not inside(*c) and not inside(*d)
   f=lambda a:(W-1-a[0],2*y0-1-a[1])
   assert edge(f(a),f(b)) in E and not inside(*f(c)) and not inside(*f(d))
 # Outer mutual-join ports left and right in unmodified regions.
 y0=R+h//2+3*q
 for x in [p,W-s+2*p]:
  assert edge((x,y0),(x-p,y0+q)) in E and edge((x,y0+p),(x-p,y0+p+q)) in E
 return W,H,len(E)
def main():
 for p,q in [(1,2),(2,3),(1,4),(2,5),(3,4)]:
  s=p+q;P=p*p+q*q;D=4*p*q;C=D*(2*s*q//D+3)
  for r in [p,q]:
   for odd in [0,1]:
    h=16*(s*q+P+q)+odd
    print(p,q,r,build(p,q,r,C,h))
  widths=(2*p*s+C,2*q*s+C)
  assert gcd(gcd(*widths),D)==2
  seen={0};todo=[0]
  while todo:
   j=todo.pop()
   for width in widths:
    i=(j+width)%D
    if i not in seen:seen.add(i);todo.append(i)
  assert seen==set(range(0,D,2))
 print('PASS: 20 annuli, all moves/coverage/degrees/join candidates/connectivity; both hole-band joint families, external ports, width residues; missing-edge and illegal-move negative controls.')
if __name__=='__main__':main()
