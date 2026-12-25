"""Replay exact certificates. Only Python 3 standard library needed."""
from itertools import product, permutations
from pathlib import Path
from math import gcd
from array import array
import sys
ROOT=Path(__file__).resolve().parent
WORD='302103023010230101321013212102121023230232301323013032130'
PERMS=tuple(permutations(range(4)))

def lower(w):
    return len(w)==57 and set(w)<=set('0123') and all(
        w[i]!=w[i+d*d] for d in range(1,8) for i in range(57-d*d))

def graph(name):
    if name.startswith('j'):
        j=int(name[1:])
        assert 1<=j<=8
        n=115 if j==1 else 110
        assert n-1<=57*(1+j)
        dist={abs(d*(d+j)) for d in range(-n-j,n+1)}
        return [tuple(i for i in range(n) if 0<abs(i-v) in dist) for v in range(n)], []
    assert name in ('near','far')
    w,h,k=(14,58,7) if name=='near' else (11,65,8)
    ids={(u,v):0 for u,v in product(range(w),range(h)) if (u+v)%2==0}
    ids.update({uv:i for i,uv in enumerate(ids)})
    adj=[tuple(ids[t] for d in range(1,k+1) for a,b in product((-1,1),repeat=2)
               if (t:=(u+a*d,v+b*d*d)) in ids) for u,v in ids]
    blocks=[]
    if name=='near':
        for u,v in ids:
            if u+4>=w or v<2 or v+38>=h:continue
            for p in (0,1):
                block=[(ids[u+2*x,v+4*y],2*(x%2)+((y-x)//2)%2)
                       for x in range(3) for y in range(10) if (x+y)%2==p]
                assert len(block)==15
                blocks.append(block)
    return adj,blocks

def read(name):
    xs=array('H')
    xs.frombytes((ROOT/(name+'.bin')).read_bytes())
    if sys.byteorder!='little':xs.byteswap()
    return xs

def replay(name,xs):
    adj,blocks=graph(name)
    colors=[-1]*len(adj)
    pos=traps=leaves=depth=0
    def visit(used,k):
        nonlocal pos,traps,leaves,depth
        depth=max(depth,k)
        assert pos<len(xs),'incomplete'
        v=xs[pos];pos+=1
        if v>=4096:
            index,r=divmod(v-4096,24)
            assert index<len(blocks),'unknown block'
            assert all(colors[i]==PERMS[r][j] for i,j in blocks[index]),'wrong pattern'
            traps+=1
            return
        assert v<len(adj) and colors[v]==-1,'invalid vertex'
        # Any unused colour can be renamed to the first unused colour.
        choices=(1<<min(used+1,4))-1
        for i in adj[v]:
            if colors[i]>=0:choices&=~(1<<colors[i])
        if not choices:leaves+=1
        while choices:
            a=(choices & -choices).bit_length()-1
            choices^=1<<a
            colors[v]=a
            visit(max(used,a+1),k+1)
        colors[v]=-1
    visit(0,0)
    assert pos==len(xs),'trailing data'
    return pos,leaves,traps,depth

def test_window(e,f):
    assert e>2*f>=0
    K,M=4*e+2*f,8*e
    g=gcd(K,M)
    a,b=M//g,-K//g
    assert a>0 and (a%2 or b%2) and K*a+M*b==0
    assert 4*f-4*e < -2*e and 40*e>38*e+4*f
    for d,t in [(1,3),(3,1),(2,2)]:
        assert (d%2,((d*d-d)//2)%2)==(t%2,((-t*t-t)//2)%2)
        assert 0<4*e*t*t-2*f*t and 4*e*(t*t+d*d)+2*f*(d-t)<=40*e+4*f

def main():
    if not __debug__:raise SystemExit("Assertions required")
    assert lower(WORD)
    assert not lower(WORD[:-1])
    assert not lower(WORD[0]+WORD[0]+WORD[2:])
    assert not lower('4'+WORD[1:])
    for f in range(64):
        for e in range(2*f+1,2*f+65):test_window(e,f)
    for name in ['j'+str(j) for j in range(1,9)]+['far','near']:
        xs=read(name)
        print(name,'nodes, conflicts, blocks, depth',replay(name,xs),flush=True)
    for name,bad,reason in [('j1',read('j1')[:-1],'incomplete'),
          ('j2',read('j2').tolist()+[0],'trailing data'),('far',[4000],'invalid vertex'),
          ('near',[4096],'wrong pattern'),('near',[65535],'unknown block')]:
        try:replay(name,bad)
        except AssertionError as err:assert str(err)==reason
        else:raise AssertionError('mutation accepted')
    print('PASS lower, 10 trees, 4096 window tests, 8 guarded mutations')
if __name__=='__main__':main()
