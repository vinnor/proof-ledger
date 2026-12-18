"""Run with standard Python 3, assertions enabled. No external packages."""
from itertools import combinations
from math import gcd

# One line per tile position. Each integer encodes (a,b,c,d) little-endian base 9.
W = {
    4: [(2184,4096,1541), (5871,1546,6212), (2096,213,5529),
        (3900,4027,6407)],
    5: [(807,6008,261), (5901,6043,1718), (2506,5641,6252),
        (3770,6219,3664), (4264,3950,6177)],
    7: [(807,6008,261), (1516,3875,1718), (314,770,6049),
        (4013,4267,6143), (1558,653,5570), (2418,1408,3987),
        (3951,3997,6458)]
}

def decode(r):
    return tuple(r//9**i % 9 for i in range(4))

def verify_word(T):
    n = len(T)
    H = []
    for row in T:
        U = [[[] for _ in range(3)] for _ in range(3)]
        for r in row:
            a,b,c,d = decode(r)
            S = a+b+c
            U[0][0].append((d+S) % 3)
            U[0][1].append((d-S) % 3)
            for i,x in enumerate((a,b,c)):
                j = 2 if i == 2 else 1
                U[j][0].append(x)
                U[j][1].append((d+S-2*x+3*i) % 9)
                U[j][2].append((d-S+2*x+3*i) % 9)
        assert sorted(U[0][0]) == sorted(U[0][1]) == [0,1,2]
        H.append(U)
    for t in range(n):
        for k,shift in enumerate((-1,2,2)):
            assert sorted(H[t][1][k]+H[(t+shift)%n][2][k]) == list(range(9))
    assert sorted(H[-1][2][0]) == [3,4,7]
    for t in (0,1):
        assert sorted(H[t][2][1]) == [0,3,5]
        assert sorted(H[t][2][2]) == [1,2,7]

def columns(p):
    assert gcd(p,6)==1 and p>=5
    n = 5 if p%4==1 else 7
    T = W[n]+W[4]*((p-n)//4)
    inv9 = pow(9,-1,p)
    def crt(x,y):
        return x%9 + 9*((y-x%9)*inv9%p)
    for t,row in enumerate(T):
        for r in row:
            a,b,c,d = decode(r)
            X = [crt(a,t),crt(b,t),crt(c,t+1)]
            for i in range(3):
                x,y,u = X[i:]+X[:i]
                z = crt(d+3*i,0)
                yield (x,-x,z-u-y,z-u+y,2*u)

def direct(v,L):
    assert len(L) == v
    assert len({e%v for *_,e in L}) == v
    for i,j in combinations(range(4),2):
        for flag in (0,1):
            coef = flag*((j>=2)-(i>=2))
            assert len({(c[j]-c[i]+coef*c[4])%v for c in L}) == v

# Seeds: 27 is Lu, Example 4.5, expanded by reflection. New lifts: 81, 243.
SEEDS = {27: [(0, 1, -1, 0), (2, 3, 10, 8), (4, 8, 20, 6), (6, 22, 12, 8), (9, 11, 14, 1),
      (-2, -10, -3, -8), (-4, -20, -8, -6), (-6, -12, -22, -8), (-9, -14, -11, -1)],
 81: [(54, 53, 28, 27), (55, 80, 0, 36), (26, 27, 1, 45), (56, 37, 30, 62), (57, 64, 29, 44),
      (10, 2, 3, 26), (52, 24, 44, 19), (17, 51, 79, 28), (78, 25, 71, 37), (58, 74, 35, 60),
      (62, 20, 31, 15), (47, 4, 8, 51), (23, 19, 61, 21), (7, 46, 77, 57), (73, 50, 34, 12),
      (60, 12, 22, 35), (76, 39, 6, 44), (66, 33, 49, 53), (21, 59, 15, 46), (42, 5, 48, 55),
      (32, 75, 69, 64), (9, 41, 38, 55), (11, 14, 63, 37), (68, 36, 65, 19), (45, 13, 43, 80),
      (40, 70, 18, 62), (16, 67, 72, 17)],
 243: [(54, 134, 109, 27), (215, 190, 135, 216), (28, 53, 216, 0), (217, 242, 81, 198),
       (80, 0, 136, 225), (162, 161, 55, 90), (26, 189, 82, 126), (27, 1, 107, 153),
       (163, 108, 188, 18), (56, 111, 118, 62), (199, 30, 137, 89), (192, 218, 37, 35),
       (219, 29, 64, 125), (226, 110, 138, 71), (191, 57, 145, 179), (91, 83, 3, 26),
       (164, 165, 10, 215), (84, 2, 172, 242), (133, 105, 125, 181), (186, 52, 206, 208),
       (44, 214, 24, 235), (179, 79, 51, 28), (213, 160, 17, 217), (241, 98, 132, 82),
       (240, 233, 106, 37), (187, 71, 78, 145), (152, 159, 25, 172), (139, 155, 35, 60),
       (74, 197, 220, 6), (116, 236, 58, 33), (143, 182, 31, 96), (20, 224, 112, 123),
       (193, 62, 101, 150), (47, 166, 89, 51), (4, 170, 128, 78), (8, 85, 209, 186),
       (104, 100, 223, 102), (181, 185, 142, 48), (61, 23, 19, 237), (169, 158, 127, 57),
       (208, 239, 88, 165), (77, 7, 46, 192), (235, 115, 131, 12), (50, 34, 154, 201),
       (196, 73, 212, 66), (141, 174, 103, 197), (93, 184, 222, 224), (22, 12, 60, 89),
       (76, 201, 6, 125), (39, 157, 168, 71), (87, 238, 120, 17), (228, 114, 211, 215),
       (195, 49, 147, 242), (130, 33, 66, 107), (183, 140, 15, 208), (59, 102, 177, 235),
       (96, 21, 221, 19), (204, 5, 210, 136), (167, 48, 123, 1), (129, 86, 42, 190),
       (194, 69, 237, 226), (75, 150, 32, 10), (231, 113, 156, 199), (90, 203, 119, 55),
       (122, 200, 9, 163), (38, 41, 171, 109), (173, 63, 14, 199), (95, 225, 11, 64),
       (144, 92, 176, 91), (230, 65, 36, 19), (117, 146, 149, 46), (227, 68, 198, 235),
       (207, 124, 13, 80), (175, 205, 126, 26), (43, 45, 94, 134), (40, 99, 232, 62),
       (70, 180, 202, 89), (18, 121, 151, 35), (97, 234, 148, 17), (229, 153, 178, 206),
       (72, 16, 67, 71)]}

def finite_columns(v,rows):
    assert 3*len(rows)==v
    for a,b,c,d in rows:
        for i in range(3):
            X=[a,b,c]
            x,y,u=X[i:]+X[:i]
            z=d+i*(v//3)
            yield (x,-x,z-u-y,z-u+y,2*u)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for n,T in W.items():
        assert len(T)==n
        verify_word(T)
    print("PASS: all local and seam identities (tiles 4, 5, 7)")
    samples=[p for p in range(5,200) if gcd(p,6)==1]
    for p in samples:
        direct(9*p,list(columns(p)))
    print("PASS:",len(samples),"cyclic matrices including adders, p=5..199 coprime to 6")
    bad=list(columns(7))
    a,b,c,d,e=bad[0]
    bad[0]=(a,b,c,d,bad[1][4])
    try:
        direct(63,bad)
    except AssertionError:
        print("PASS: duplicate adder rejected")
    else:
        raise AssertionError("negative control")

    for v,rows in SEEDS.items():
        direct(v,list(finite_columns(v,rows)))
        print("PASS: finite witness",v,"all six differences before and after; adder")
        broken=list(finite_columns(v,rows))
        broken[0]=broken[1]
        try:
            direct(v,broken)
        except AssertionError:
            print("PASS: repeated column rejected",v)
        else:
            raise AssertionError("finite negative control")

    # Preserve the original matrix and the adder permutation; test the shift itself.
    for v in (27,81,243):
        matrix=list(finite_columns(v,SEEDS[v]))
        e,f=matrix[0][-1],matrix[1][-1]
        assert e%v != f%v
        matrix[0]=matrix[0][:4]+(f,)
        matrix[1]=matrix[1][:4]+(e,)
        try:
            direct(v,matrix)
        except AssertionError:
            print("PASS: transposed permutation adder rejected",v)
        else:
            raise AssertionError("shift condition not detected")
