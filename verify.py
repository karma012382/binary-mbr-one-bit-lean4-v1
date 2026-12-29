"""Integer checks for the binary minimum-bandwidth constructions."""
import ast
from itertools import combinations as subsets, permutations, product
from pathlib import Path
import sys

errors = []
def check(ok, label):
    if not ok:
        errors.append(label)

def rank(rows):
    basis = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in basis:
                basis[p] = x
                break
            x ^= basis[p]
    return len(basis)

def span(rows):
    out = [0]
    for x in rows:
        out += [x ^ y for y in out]
    return out

def mul(x, y, poly=11):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x.bit_length() == poly.bit_length():
            x ^= poly
        y >>= 1
    return z

def edge(a,b):
    return (a,b) if a < b else (b,a)

V = range(8)
E = list(subsets(V,2))
F = range(7)
blocks = [list(subsets(t,2)) for t in subsets(V,4)]
printed = [9,17,20,53,31,21,58,42,10,11,25,37,52,60,44,46,34,27,
           51,59,63,38,30,54,23,39,13,41]
G = [4101520,1620785,365945,2815971,1048079,4153205] + [1<<j for j in range(22)]
seeds = (9,17,20,58)

def action(r,s):
    return [mul(r,z & 7) + 8*mul(s,z >> 3) for z in range(64)]

def orbit(step,z):
    out = []
    for _ in F:
        out.append(z)
        z = step[z]
    return out

families = [[edge(i,(i+d)%7) for i in F] for d in (1,2,3)] + [[(i,7) for i in F]]
def assemble(step,vs):
    return {e:z for es,v in zip(families,vs) for e,z in zip(es,orbit(step,v))}

H = assemble(action(2,5),seeds)
check([H[e] for e in E] == printed,'recurrence')
def coverage(h):
    return set().union(*(span((h[i,j],h[i,7],h[j,7])) for i,j in subsets(F,2))) - {0}

def basic():
    inv = [0]+[next(j for j in V if mul(i,j)==1) for i in range(1,8)]
    check(all(rank(inv[i^j] for i,j in subsets(t,2))==3 for t in subsets(V,3)),'triangles')
    check(all((2*(1<<t)+2)*((1<<t)-1)+1 == (1<<(2*t+1))-1 for t in range(2,32)),'packing')
    h = dict(H)
    if '--force-fail' in sys.argv:
        h[0,1] ^= 1
    check(all(rank(h[e] for e in b)==6 for b in blocks),'cliques')
    check(all(all(sum(((h[e]>>i)&1)*((g>>j)&1) for e,g in zip(E,G))%2==0
                        for i in range(6)) for j in range(22)),'orthogonality')
    check([h[e] for e in E]==printed,'column list')
    check(all(rank(g for e,g in zip(E,G) if e not in b)==22 for b in blocks),'collectors')
    check(all(rank(g for e,g in zip(E,G) if i in e)==7 for i in V),'stars')
    check((G[0]^G[1]) not in G,'basis change')
    check(all(sum(rank(H[x] for x in b if x!=e)<6 for b in blocks)==15 and
              sum(rank(g for x,g in zip(E,G) if x not in b and x!=e)<22 for b in blocks)==55
              for e in E),'deletions')
    print('Triangles 56, cliques 70, collectors 70, node bases 8, parity entries 132, deletions 28')

def extend():
    tests = [(t,set(span(H[e] for e in subsets(t,2)))) for t in subsets(F,3)]
    partial = [()]
    counts = [1]
    for i in F:
        # Every nonempty subsum of assigned new columns must avoid the old plane.
        needed = [(t,L) for t,L in tests if i in t]
        out = []
        for row in partial:
            banned = set()
            for t,L in needed:
                for y in span(row[j] for j in t if j<i):
                    banned.update(y^x for x in L)
            out.extend(row+(z,) for z in range(64) if z not in banned)
        partial = out
        counts.append(len(out))
    print('Star prefixes',counts,'completion',partial)
    check(partial==[tuple(H[i,7] for i in F)] and counts==[1,8,32,48,14,1,1,1],'completion')

def groups():
    coords = span(printed[:6])
    check(len(set(coords))==64,'basis')
    at = {x:i for i,x in enumerate(coords)}
    good = []
    for p in permutations(V):
        images = [H[edge(p[i],p[j])] for i,j in E]
        L = span(images[:6])
        if all(L[at[x]]==y for x,y in zip(printed,images)):
            good.append(p)
    check(set(good)=={tuple((i+t)%7 for i in F)+(7,) for t in F},'vertex group')
    S = set(printed)
    def stabilizer(base):
        maps = [[0]]
        counts = [1]
        for depth in range(6):
            nxt = []
            for L in maps:
                for x in S.difference(L):
                    more = [x^y for y in L]
                    if all((base[len(L)+j] in S)==(y in S) for j,y in enumerate(more)):
                        nxt.append(L+more)
            maps = nxt
            counts.append(len(maps))
        print('Scalar prefixes',counts)
        return {tuple(L[base.index(x)] for x in range(64)) for L in maps}
    second = [0]
    for _ in range(6):
        v = max(sorted(S.difference(second)),key=lambda y:sum((x^y) in S for x in second))
        second += [x^v for x in second]
    maps = stabilizer(coords)
    check(len(maps)==42 and maps==stabilizer(second),'scalar group')
    print('Vertex group',len(good),'scalar group',len(maps))


def cyclic():
    # An orbit representative for every four-set, indexed by family and phase.
    where = {e:(i,j) for i,es in enumerate(families) for j,e in enumerate(es)}
    reps = [tuple(where[e] for e in subsets(t,2)) for t in subsets(V,4)
            if t==min(tuple(sorted((i+r)%7 if i!=7 else 7 for i in t)) for r in F)]
    check(len(reps)==10,'cyclic representatives')
    split = []
    for k in range(4):
        parts = {tuple(sorted(z for z in b if z[0]<=k)) for b in reps}
        split.append(sorted((b for b in parts if len(b)>1 and b[-1][0]==k),key=len,reverse=True))
    answers = set()
    for r,s in ((2,5),(2,2),(5,5),(2,1),(5,1)):
        step = action(r,s)
        rows = {x:orbit(step,x) for x in range(1,64) if step[x]!=x}
        def visit(vs,used):
            k = len(vs)-1
            for part in split[k]:
                if rank(rows[vs[a]][b] for a,b in part)!=len(part):
                    return 0
            if k==3:
                h = assemble(step,vs)
                check(all(rank(h[e] for e in b)==6 for b in blocks),'orbit replay')
                check(len(coverage(h))==63,'full cover')
                answers.add(vs)
                return 1
            return sum(visit(vs+(x,),used.union(xs)) for x,xs in rows.items() if x not in used)
        starts = [1,9] if s==1 else [1+8*y for y in V]+[8]
        counts = [visit((x,),set(rows[x])) for x in starts]
        print('Order seven',r,s,counts)
        check(counts==([0]+[6]*7+[0] if r!=s and s==5 else [0]*len(starts)),'order seven')
    iso = set()
    for u,swap in product((1,2,4),(False,True)):
        def idx(i):
            return 7 if i==7 else (u*(-1 if swap else 1)*i)%7
        def frob(x):
            for _ in range(u.bit_length()-1):
                x = mul(x,x)
            return x
        T = {}
        for (i,j),z in H.items():
            x,y = frob(z&7),frob(z>>3)
            T[edge(idx(i),idx(j))] = (y,x) if swap else (x,y)
        scale = next(a for a in V if mul(a,T[0,1][0])==1)
        for b in range(1,8):
            iso.add(tuple(mul(scale,x)+8*mul(b,y) for x,y in (T[0,j] for j in (1,2,3,7))))
    check(answers==iso and len(iso)==42,'isomorphisms')
    print('Normalized solutions',len(answers),'cover all 63')

def translations():
    points = list(product(range(3),repeat=2))
    def add(x,y):
        return ((x[0]+y[0])%3,(x[1]+y[1])%3)
    D = [(1,0),(0,1),(1,1),(1,2)]
    pos = {edge(p,add(p,d)):(i,p) for i,d in enumerate(D) for p in points}
    reps = [tuple(pos[e] for e in subsets(t,2)) for t in subsets(points,4)
            if t==min(tuple(sorted(add(v,p) for v in t)) for p in points)]
    check(len(reps)==14 and len(pos)==36,'affine representatives')
    def orbit4(f,x,y):
        return {p:f+4*mul(x,1<<i if i<2 else 3,7)+16*mul(y,1<<j if j<2 else 3,7)
                for p in points for i,j in [p]}
    R = range(4)
    A = [orbit4(f,1,y) for f,y in product(R,repeat=2) if f or y]
    B = [orbit4(f,x,1) for f,x in product(R,repeat=2) if f or x]
    C = [orbit4(1,x,y) for x,y in product(R,repeat=2) if x or y]
    D2 = [orbit4(2,x,y) for x,y in product(R,repeat=2) if x or y]
    total = passed = 0
    for rows in product(A,B,C,C+D2):
        total += 1
        if all(rank(rows[i][p] for i,p in b)==6 for b in reps):
            passed += 1
    print('Translations',total,'survivors',passed)
    check((total,passed)==(101250,0),'translations')

def polynomials():
    for d in (1,2,3):
        for v in range(1<<d,2<<d):
            r = 73
            while r.bit_length()>d:
                r ^= v << (r.bit_length()-1-d)
            check(r!=0,'cyclotomic factor')
    for z in range(64):
        w = z
        total = 0
        for j in range(7):
            if j%2==0:
                total ^= w
            w ^= w>>1
        check(total==0,'nilpotence')

tree = list(ast.walk(ast.parse(Path(__file__).read_bytes())))
floats = sum(isinstance(n,ast.Constant) and isinstance(n.value,float) for n in tree)
div = sum(isinstance(n,ast.Div) for n in tree)
check(floats==div==0,'arithmetic')
basic()
extend()
groups()
cyclic()
polynomials()
translations()
print(f'FloatOps={floats} AstDiv={div} BAD={len(errors)}',errors)
sys.exit(int(bool(errors)))