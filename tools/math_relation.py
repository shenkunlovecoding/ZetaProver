"""ZF graph constructions via Cartesian separation. Formulas use raw relation.zp normal forms."""
from pathlib import Path
import re
from zp_proof import emit

ROOT=Path(__file__).resolve().parents[1]
BASE=Path('math/function/relations')

def binary(a,b,op):return f'({a} {b} {op})'
def mem(a,b):return binary(a,b,'∈')
def eq(a,b):return binary(a,b,'=')
def both(a,b):return binary(a,b,'∧')
def imp(a,b):return binary(a,b,'→')
def lam(x,f):return f'(λ{x}. {f})'
def allq(x,f):return f'({lam(x,f)} ∀)'
def ex(x,f):return f'({lam(x,f)} ∃)'
def kp(x,y,p):
    single=allq('bz',eq(mem('bz','bw'),eq('bz',x)))
    pair=allq('bz',eq(mem('bz','bw'),binary(eq('bz',x),eq('bz',y),'∨')))
    return allq('bw',eq(mem('bw',p),binary(single,pair,'∨')))
def pi(r,x,y):return ex('bp',both(mem('bp',r),kp(x,y,'bp')))
def cart(a,b,p):return ex('rx',both(mem('rx',a),ex('ry',both(mem('ry',b),kp('rx','ry',p)))))
def rel(r,a,b):return allq('rp',imp(mem('rp',r),cart(a,b,'rp')))
def predicate(kind,x,y,r='r',s='s'):
    if kind=='identity':return eq(x,y)
    if kind=='inverse':return pi(r,y,x)
    if kind=='restrict':return pi(r,x,y)
    if kind=='compose':return ex('bz0',both(pi(r,x,'bz0'),pi(s,'bz0',y)))
    if kind=='constant':return eq(y,'j')
    if kind=='piecewise':return binary(both(mem(x,'d'),pi(r,x,y)),both(imp(mem(x,'d'),'False'),pi(s,x,y)),'∨')
    raise ValueError(kind)
def graph(kind,t='t',a='a',c='c',r='r',s='s'):
    if kind=='identity':c=a
    cond=both(both(mem('x',a),mem('y',c)),predicate(kind,'x','y',r,s))
    return both(rel(t,a,c),allq('x',allq('y',eq(pi(t,'x','y'),cond))))

class Proof:
    directory = BASE
    prefix = 'rel_'
    def __init__(self,name,imports=()):
        self.name=name
        self.lines=['theory zf', *imports]
        self.public=[]
    def step(self,rule,*args):
        name=f's{len(self.lines)}'
        self.lines.append(f"{name} = {rule}({', '.join(args)})")
        return '@'+name
    def app(self,h,*args):return self.step('specialize',h,*args)
    def ax(self,rule,a,b,*args):return self.app(self.step('ax_'+rule,a,b),*args)
    def assume(self,f):return self.step('assume',f)
    def ded(self,h,*hyps):
        for k in reversed(hyps):h=self.step('deduct_hyp',h,k)
        return h
    def gen(self,x,h):return self.step('generalize',x,h)
    def intro(self,v,body,x,h):return self.step('exists_intro',lam(v,body),x,h)
    def open(self,h,x):return self.step('witness',h,x)
    def close(self,h,x,k):return self.step('finish_witness',h,x,k)
    def pair(self,a,b,h,k):return self.ax('and_intro',a,b,h,k)
    def split(self,a,b,h):return self.ax('and_left',a,b,h),self.ax('and_right',a,b,h)
    def left(self,a,b,h,k):return self.ax('iff_left',a,b,h,k)
    def right(self,a,b,h,k):return self.ax('iff_right',a,b,h,k)
    def rewrite(self,e,h):return self.step('rewrite',e,h)
    def pub(self,name,h,goal):
        assert self.lines[-1].startswith(h[1:]+' = ')
        name=self.prefix+name
        self.lines[-1]=name+' = '+self.lines[-1].split(' = ',1)[1]
        self.public.append((name,goal))
        return '@'+name
    def save(self,params):
        path=self.directory/(self.name+'.zp')
        self.lines.append('check '+self.public[-1][1])
        emit(ROOT/'library'/path,self.lines)
        bindings=', '.join(f'{x} := {x}' for x in params.split())
        lines=['theory zf',f'import lib = "../../../../library/{path}" ({bindings})']
        for i,(name,goal) in enumerate(self.public):
            lines.extend([f'term Goal{i} = {goal}',f'h{i} = assume($Goal{i})',f'id{i} = deduct_hyp(@h{i}, @h{i})',f'use{i} = mp(@lib::{name}, @id{i})'])
        emit(ROOT/'examples'/path,lines+[f'check $Goal{i}'])

def construct(kind):
    p=Proof(kind,['import cart = "../../../set/cartesian.zp"','import op = "../../../set/ordered_pair.zp"'])
    a,c='a',('a' if kind=='identity' else 'c')
    prop=lambda x,y:predicate(kind,x,y)
    bounded_graph(p, a, c, prop, kind == 'piecewise')
    p.save({'identity':'a', 'compose':'a c r s', 'piecewise':'a c r s d', 'constant':'a c j'}.get(kind,'a c r'))


def bounded_graph(p, a, c, prop, grouped=False):
    """Materialize a first-order point predicate as a set of ordered pairs.

    Callers provide a fresh Proof importing cart and op. Coordinate templates
    must avoid the local names x,y,u,v,p,k,t. ax_sep checks admissibility.
    """
    test=lambda z:ex('u',ex('v',both(kp('u','v',z),prop('u','v'))))
    ec=p.app('@cart::cartesian_exists',a,c)
    hc=p.open(ec,'k')
    et=p.step('ax_sep','k',lam('p',test('p')))
    ht=p.open(et,'t')
    # Each member of t is a pair in a × c.
    hp=p.assume(mem('p','t'))
    both_k=p.left(mem('p','t'),both(mem('p','k'),test('p')),p.app(ht,'p'),hp)
    hk,eu=p.split(mem('p','k'),test('p'),both_k)
    elem=p.left(mem('p','k'),cart(a,c,'p'),p.app(hc,'p'),hk)
    hrel=p.gen('p',p.ded(elem,hp))
    xy=pi('t','x','y')
    bounds=both(mem('x',a),mem('y',c))
    cond=both(bounds,prop('x','y'))
    hxy=p.assume(xy)
    hbounds=p.app('@base::pairin_endpoints','t',a,c,'x','y',hrel,hxy)
    hpp,hkp=p.split(mem('p','t'),kp('x','y','p'),p.open(hxy,'p'))
    # Instantiate the previously derived implication without repeating separation.
    hexu=p.app(p.ded(eu,hp),hpp)
    hexv=p.open(hexu,'u')
    huv,hprop=p.split(kp('u','v','p'),prop('u','v'),p.open(hexv,'v'))
    hinj=p.app('@op::kpair_injective','u','v','x','y','p',huv,hkp)
    ux,vy=p.split(eq('u','x'),eq('v','y'),hinj)
    # A coordinate may occur repeatedly in a Kuratowski pair. Apply one
    # rewrite per free occurrence; generated predicates never bind u or v.
    counts = [(equality, len(re.findall(rf'\b{var}\b', prop('u','v'))))
              for var,equality in [('u',ux),('v',vy)]]
    if grouped:
        order=[equality for equality,n in counts for _ in range(n)]
    else:
        order=[equality for i in range(max(n for _,n in counts)) for equality,n in counts if i < n]
    for equality in order:
        hprop=p.rewrite(equality,hprop)
    hcond=p.pair(bounds,prop('x','y'),hbounds,hprop)
    fwd=p.ded(p.close(hxy,'p',p.close(hexu,'u',p.close(hexv,'v',hcond))),hxy)
    # Conversely, construct the pair and prove it meets both membership tests.
    hcond=p.assume(cond)
    hb,hprop=p.split(bounds,prop('x','y'),hcond)
    hx,hy=p.split(mem('x',a),mem('y',c),hb)
    ep=p.app('@op::kpair_exists','x','y')
    hkp=p.open(ep,'p')
    yy=p.pair(mem('y',c),kp('x','y','p'),hy,hkp)
    ey=p.intro('v',both(mem('v',c),kp('x','v','p')),'y',yy)
    xx=p.pair(mem('x',a),ex('v',both(mem('v',c),kp('x','v','p'))),hx,ey)
    exx=p.intro('u',both(mem('u',a),ex('v',both(mem('v',c),kp('u','v','p')))),'x',xx)
    hk=p.right(mem('p','k'),cart(a,c,'p'),p.app(hc,'p'),exx)
    good=p.pair(kp('x','y','p'),prop('x','y'),hkp,hprop)
    ev=p.intro('v',both(kp('x','v','p'),prop('x','v')),'y',good)
    eu=p.intro('u',ex('v',both(kp('u','v','p'),prop('u','v'))),'x',ev)
    both_k=p.pair(mem('p','k'),test('p'),hk,eu)
    hpt=p.right(mem('p','t'),both(mem('p','k'),test('p')),p.app(ht,'p'),both_k)
    member=p.pair(mem('p','t'),kp('x','y','p'),hpt,hkp)
    pin=p.intro('bp',both(mem('bp','t'),kp('x','y','bp')),'p',member)
    back=p.ded(p.close(ep,'p',pin),hcond)
    spec=p.step('generalize_as',lam('x',allq('y',eq(xy,cond))),'x',p.step('generalize_as',lam('y',eq(xy,cond)),'y',p.step('iff_intro',fwd,back)))
    hgraph=p.pair(rel('t',a,c),allq('x',allq('y',eq(xy,cond))),hrel,spec)
    spec_graph = both(rel('t',a,c),allq('x',allq('y',eq(xy,cond))))
    goal=p.intro('t',spec_graph,'t',hgraph)
    result=p.close(ec,'k',p.close(et,'t',goal))
    p.pub(p.name+'_exists',result,ex('t',spec_graph))
    p.lines.insert(1,'import base = "../../../set/relation.zp"')

if __name__=='__main__':
    for kind in ['identity','inverse','restrict','compose','constant','piecewise']:construct(kind)
