"""Python 3, no dependencies. Exact factor-amalgamation certificate; see paper.tex."""
from itertools import combinations

if not __debug__:
    raise SystemExit('Run without -O: arithmetic assertions are required.')
A = (16,32,64,128,256,512)
B = (18,36,74,130,256,510)
Q = (
 (0,36,90,18,0,0),
 (288,0,252,36,0,0),
 (576,1080,0,712,0,0),
 (1152,2304,4098,0,766,0),
 (2304,4608,9472,15874,0,510),
 (4590,9180,18870,33150,64770,0))
def check(Q,B=B,damage=False):
    N=sum(B); n=len(B)
    assert n==6 and len(Q)==n and all(len(row)==n for row in Q)
    assert sum(A)+15==1023 and tuple(A)==tuple(2**k for k in range(4,10))
    assert N==1024 and all(type(b) is int and b>0 and not b%2 for b in B)
    assert all(Q[i][i]==0 and sum(Q[i])==A[i]*B[i]//2 for i in range(n))
    assert all(type(Q[i][j]) is int and 0<=Q[i][j]<=A[i]*B[j]//2 for i in range(n) for j in range(n))
    assert all(2*(Q[i][j]+Q[j][i])==B[i]*B[j] for i,j in combinations(range(n),2))
    # Factor labels 0..3 are absent from the new layer; 4..9 are its six colors.
    agg={}; rounds=0
    def addfactor(label,edges):
        nonlocal rounds
        degree=[0]*n; rounds+=1
        for (i,j),v in edges.items():
            assert type(v) is int and v>=0
            if not v:continue
            assert len({label,i+4,j+4})==2
            degree[i]+=v;degree[j]+=v
            key=tuple(sorted((i,j)));agg[key]=agg.get(key,0)+v
        assert tuple(degree)==B
    for c in range(4):
        for _ in range(2**c):
            addfactor(c,{(j,j):B[j]//2 for j in range(n)})
    for i,a in enumerate(A):
        # Deal all Q_ij tokens cyclically, starting each column where previous ended.
        counts=[[0]*n for _ in range(a)];r=0
        for j,x in enumerate(Q[i]):
            for _ in range(x):
                counts[r][j]+=1;r=(r+1)%a
        assert r==0
        for k,row in enumerate(counts):
            e={}
            for j,v in enumerate(row):
                if j==i:assert not v;continue
                e[i,j]=2*v;e[j,j]=(B[j]-2*v)//2
            if damage and (i,k)==(0,0):e[0,0]=1
            addfactor(i+4,e)
    assert rounds==N-1
    for i in range(n):
        for j in range(i,n):
            assert agg.get((i,j),0)==(B[i]*B[j] if i<j else B[i]*(B[i]-1)//2)
    assert sum(agg.values())==N*(N-1)//2
    return rounds,sum(agg.values())
if __name__=='__main__':
    print('rounds, edges:',check(Q))
    faulty=[list(row) for row in Q];faulty[0][1]-=1;faulty[0][2]+=1
    for case in (lambda:check(faulty),lambda:check(Q,B=(17,37,74,130,256,510)),lambda:check(Q,damage=True)):
        try:case()
        except AssertionError:pass
        else:raise RuntimeError('negative control accepted')
    print('[OK] 3 negative controls rejected; compressed integer certificate only.')
