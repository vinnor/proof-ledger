"""Exact independently executable certificate for the Zhu-Shao conjecture.
No network or solver needed. Python 3.10+ standard library only."""
from math import gcd
import json

if not __debug__:
    raise RuntimeError("Run without optimization: assertions verify the certificate.")

def graph_ok(n,a,b,word):
    if n<=0 or (2*a)%n==0 or (2*b)%n==0:return False
    if len(word)!=3*n or not set(word)<=set("01234"):return False
    G=[[] for _ in range(2*n)]
    for i in range(n):
        for j,(v,w) in enumerate(((i,(i+a)%n),(i,n+i),(n+i,n+(i+b)%n))):
            G[v].append((w,3*i+j));G[w].append((v,3*i+j))
    for v,adj in enumerate(G):
        if len({w for w,e in adj})!=3 or len({word[e] for w,e in adj})!=3:return False
        # Every alternating 4-edge path/cycle is a nonbacktracking walk.
        for w,e in adj:
            for x,f in G[w]:
                if e==f:continue
                for y,g in G[x]:
                    if g==f or word[g]!=word[e]:continue
                    for z,h in G[y]:
                        if h!=g and word[h]==word[f]:return False
    return True
def interval_test():
    # Positions (x,y,c): integer lattice coordinates of forward anchor and slot/color offset c.
    def potentially_equal(e,f):
        x,y,c=e; X,Y,C=f
        dx=X-x;dy=y-Y
        lo=min(2*dx,3*dx)+min(2*dy,3*dy)
        hi=max(2*dx,3*dx)+max(2*dy,3*dy)
        return any((j+C-c)%5==0 for j in range(lo//2,-((-hi)//2)+1))
    def walk(x,y,layer,previous,edges):
        if len(edges)==2:assert not potentially_equal(*edges)
        if len(edges)==4:
            assert not (potentially_equal(edges[0],edges[2]) and potentially_equal(edges[1],edges[3]))
            return 1
        count=0
        for d in (-1,0,1):
            if d==-previous:continue
            if d==0:count+=walk(x,y,1-layer,0,edges+[(x,y,1)])
            elif layer==0:count+=walk(x+d,y,layer,d,edges+[(x-int(d<0),y,0)])
            else:count+=walk(x,y+d,layer,d,edges+[(x,y-int(d<0),2)])
        return count
    assert sum(walk(0,0,l,99,[]) for l in (0,1))==48
def data_test():
    for z in STRIPS:
        a,b,m,start=[z[k] for k in ('a','b','m','start')]
        h=max(a,b);c=z['core']
        assert graph_ok(m,a,b,c)
        assert set(map(int,z['ans']))==set(range(max(4,2*h+1),start+m))
        for q,w in z['ans'].items():
            n=int(q)
            assert graph_ok(n,a,b,w)
            if n>=start:
                assert w[:9*h]==(c*(3*h//m+1))[:9*h]
                assert graph_ok(n+m,a,b,c+w)
    assert sorted((z['a'],z['b']) for z in STRIPS)==[(1,1),(1,2),(1,4),(2,3)]
    for q,(k,w) in EXCEPTION.items():assert graph_ok(int(q),1,k,w)
    assert sum(len(z['ans']) for z in STRIPS)==61
    assert sorted((int(q),k) for q,(k,w) in EXCEPTION.items())==[(23,5),(29,12),(31,7),(41,9),(43,9),(53,14)]
    z=next(z for z in STRIPS if z['a']==z['b']==1)
    w=z['ans']['10']; bad_seam=w[15:]+w[:15]
    assert graph_ok(10,1,1,bad_seam)
    assert not graph_ok(14,1,1,z['core']+bad_seam)
    assert not graph_ok(10,0,1,w) and not graph_ok(10,1,5,w)
    assert not graph_ok(10,1,1,w[:-1]) and not graph_ok(10,1,1,w[:-1]+'5')
    # Proper three-coloring of the cube: its outer square alternates 0 and 1.
    assert not graph_ok(4,1,1,'020121020121')
    assert not graph_ok(5,1,2,'0'*15)
def finite_test():
    counts=[0,0,0,0]
    for n in range(4,1400):
        T=range((n+4)//5,3*n//10+1)
        for k in range(1,(n-1)//2+1):
            if gcd(n,k)>=3:counts[0]+=1;continue # Omoomi-Dastjerdi, arXiv:2410.15024, Theorem 1.
            if any(n<=5*min((t*k)%n,(-t*k)%n) and 10*min((t*k)%n,(-t*k)%n)<=3*n for t in T):counts[1]+=1;continue
            if any(gcd(n,x*k+sign*y)>max(3,2*max(x,y))
                   for a,b in [(1,1),(1,2),(1,4),(2,3)] for x,y in [(a,b),(b,a)] for sign in (-1,1)):counts[2]+=1;continue
            # A reduction modulo m, optionally exchange layers, change generator sign.
            found=False
            for mm,(l,w) in EXCEPTION.items():
                m=int(mm)
                if n%m==0 and (k%m in (l,m-l) or (k*l)%m in (1,m-1)):found=True;break
            assert found,(n,k)
            counts[3]+=1
    assert counts==[116410,364742,7417,31] and sum(counts)==488600
    return counts
# Embedded finite certificates are (outer, spoke, inner) triples.
STRIPS=json.loads('[{"a":1,"b":1,"m":4,"start":9,"ans":{"9":"230313042131242030142043421","10":"230313042410124301123404321104","11":"230313042131042230141230434012141","12":"230313042214430212034213410234012134","4":"230313042134","5":"432030412234101","6":"204130323041432313","7":"313040321140023312240","8":"132034321243012434212430"},"core":"230313042134"},{"k":2,"m":5,"start":15,"core":"314040120423231","ans":{"5":"123240301124043","6":"314042132434210401","7":"402234410101234343102","8":"410034421212034434023210","9":"414230303142042343104420031","10":"203304240101324042132304201413","11":"034421313420120324042321214402130","12":"401210134042120341014232013340124323","13":"032134304023410301423203101240343214402","14":"430020314214013432102203140040234312012143","15":"314040120423231314040120323414201032432310201","16":"314040120423231314040120023431210304042213430021","17":"314040120423231314040120423013421320404214013423012","18":"314040120423231314040120323143240401312120404132023241","19":"314040120423231314040120023431212304240102342041143030241"},"a":1,"b":2},{"a":1,"b":4,"m":5,"start":23,"ans":{"23":"132034420134201132034420134201132034212342014121340203310404212341021","24":"132034420134201132034420134201132034421134040312423101423230014432214041","25":"132034420134201132034420134201132034420034214032413320103204142034412131201","26":"132034420134201132034420134201132034420134040132241101431031423132024432214401","27":"132034420134201132034420134201132034212043141021230412203030141303240314402314021","9":"310401023314243034142430020","10":"140302243043132304021421010321","11":"401124420230304101432132203043314","12":"041124420031342123323402103240014314","13":"230134043234314012241413031314420012420","14":"012430310204341042124203034140030241103431","15":"013214310043142203032412130021341204413234302","16":"312041243041414234012342402120204430103342201043","17":"210414203130341203014341423012421132040314420201312","18":"210043121304042212403210034134404312210031423130023342","19":"023123042421120040213043314121040124420304212401231313403","20":"214303142401231041141024430302102230042314240312410201013343","21":"214031142323401123030140230042312412023310041410124032240043310","22":"304143403030213310240041124324012342210130040314412013231010431212"},"core":"132034420134201"},{"a":2,"b":3,"m":5,"start":20,"ans":{"20":"242403131301204242403131301204420304213214310102102431041210","21":"242403131301204242403131301402124134301023201142401320103042234","22":"242403131301204242403131301042240243014413414031021120123340341204","23":"242403131301204242403131301402020303143413242201102013042313241041140","24":"242403131301204242403131301424202034131143420020012431134014420231032134","7":"013021313142424240304","8":"103410402320321014424234","9":"432140210203314134041032323","10":"402241301310204040431123132342","11":"430203212013041430341324214124430","12":"241043414243304432124012041120341230","13":"102304302104423234013010230241134341204","14":"143430323204412141321034102432321231204104","15":"014414314031423231032014432140121430432230232","16":"201131410023020234342143121340402240213014314424","17":"013421313102420242314134201402310320410421324213024","18":"241301413124304040023132413241010141320032120143043242","19":"232102014304341012121423030203421314014204312103010043420"},"core":"242403131301204"}]')
EXCEPTION=json.loads('{"23":[5,"013431210310210104042421123032421013323412131203410210304240104324214"],"29":[12,"014241130032321142324041120431023131023342213104432130023242134304240340410013242301240"],"31":[7,"013324143302204431320102230310041431124431031124042230040131424304121304424131402031212340213"],"41":[9,"010430302020410210032241132024341401013234341410123301410023143324010234034140234413304124402123323412231013412023210430214"],"43":[9,"014341120403123230041123432201103423201312242103420130023321140320240013421132043120240341124241302424013412134032240301202414201"],"53":[14,"014343024412134020341241134023412102034240012312402131021243430302210310404214301421130043130240043412312240034142021230130243343010241132240301404213313401203"]}')
if __name__=="__main__":
    interval_test()
    data_test()
    counts=finite_test()
    print("PASS: all 48 phase walks; 4 cores, 61 seeds, 6 exceptional bases; negative controls.")
    print(f"PASS: {sum(counts)} finite instances: gcd/rectangle/strip/explicit = {counts}.")
