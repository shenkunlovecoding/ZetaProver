"""Relational calculus at graph membership level, using math_relation's ZF emitter."""
from math_relation import Proof, pi, mem, eq, both, imp, ex, allq, lam, rel, predicate, graph, kp


def arrow(*args):
    f=args[-1]
    for a in reversed(args[:-1]): f=imp(a,f)
    return f


def forall(vs,f):
    for v in reversed(vs): f=allq(v,f)
    return f


def finish(p,name,pre,goal,body):
    hs=[p.assume(h) for h in pre]
    r=body(*hs)
    return p.pub(name,p.ded(r,*hs),arrow(*pre,goal))


def subset(a,b):return allq('m',imp(mem('m',a),mem('m',b)))
def proj(rev,r,d):return allq('x',eq(mem('x',d),ex('y',pi(r,'y','x') if rev else pi(r,'x','y'))))


def projections(rev):
    prefix='range' if rev else 'dom'
    pair=lambda x,y:pi('r',y,x) if rev else pi('r',x,y)
    pred=lambda x:ex('y',pair(x,'y'))
    prop=lambda d:proj(rev,'r',d)
    d=mem('x','d'); e=mem('x','e'); f=pred('x')
    p=Proof(prefix)
    def left(h,m):return p.left(d,f,p.app(h,'x'),m)
    def right(h,k):return p.right(d,f,p.app(h,'x'),k)
    finish(p,prefix+'_mem',[prop('d'),d],f,left)
    finish(p,prefix+'_of_exists',[prop('d'),f],d,right)
    finish(p,prefix+'_of_pair',[prop('d'),pair('x','z')],d,lambda h,k:right(h,p.intro('y',pair('x','y'),'z',k)))
    finish(p,prefix+'_not_mem',[prop('d'),imp(f,'False')],imp(d,'False'),lambda h,k:p.ded(p.app(k,left(h,(m:=p.assume(d)))),m))
    finish(p,prefix+'_no_pair',[prop('d'),imp(d,'False')],imp(pair('x','z'),'False'),lambda h,k:p.ded(p.app(k,right(h,p.intro('y',pair('x','y'),'z',(m:=p.assume(pair('x','z')))))),m))
    def unique(h,j):
        a=p.assume(d); b=p.assume(e); jj=p.app(j,'x')
        l=p.ded(p.right(e,f,jj,left(h,a)),a)
        r=p.ded(right(h,p.left(e,f,jj,b)),b)
        allx=p.gen('x',p.step('iff_intro',l,r))
        folded=p.step('fold_pred',allx,'(d (λu. λv. ((λw. ((w u ∈) (w v ∈) =)) ∀)))','e')
        return p.app(p.step('ax_ext','d','e'),folded)
    finish(p,prefix+'_unique',[prop('d'),prop('e')],eq('d','e'),unique)
    def bounded(h,k):
        m=p.assume(d); ey=left(h,m); hy=p.open(ey,'y'); xx=p.app(k,'x','y',hy)
        return p.gen('x',p.ded(p.close(ey,'y',xx),m))
    bound=forall('xy',imp(pair('x','y'),mem('x','a')))
    finish(p,prefix+'_subset',[prop('d'),bound],subset('d','a'),bounded)
    def least(h,k):
        m=p.assume(pair('x','y')); xx=p.app(k,'x',right(h,p.intro('y',pair('x','y'),'y',m)))
        return p.gen('x',p.gen('y',p.ded(xx,m)))
    finish(p,prefix+'_subset_bound',[prop('d'),subset('d','a')],bound,least)
    p.save('a d e r x z')
    p=Proof(prefix+'_exists',['import base = "../../../set/relation.zp"'])
    hr=p.assume(rel('r','a','b')); ha=mem('x','b' if rev else 'a')
    sep=p.step('ax_sep','b' if rev else 'a',lam('x',f)); hd=p.open(sep,'d')
    inst=p.app(hd,'x'); m=p.assume(d)
    l=p.left(d,both(ha,f),inst,m)
    fwd=p.ded(p.ax('and_right',ha,f,l),m)
    ef=p.assume(f); hy=p.open(ef,'y')
    x,y=('y','x') if rev else ('x','y')
    endpoints=p.app('@base::pairin_endpoints','r','a','b',x,y,hr,hy)
    hx=p.ax('and_right' if rev else 'and_left',mem(x,'a'),mem(y,'b'),endpoints)
    con=p.pair(ha,f,p.close(ef,'y',hx),ef)
    bwd=p.ded(p.right(d,both(ha,f),inst,con),ef)
    spec=p.gen('x',p.step('iff_intro',fwd,bwd))
    result=p.close(sep,'d',p.intro('d',prop('d'),'d',spec))
    p.pub(prefix+'_exists',p.ded(result,hr),imp(rel('r','a','b'),ex('d',prop('d'))))
    p.save('a b r')



def graph_laws(kind):
    p=Proof(kind+'_laws')
    a='a'; c='a' if kind=='identity' else 'c'
    params='a t x y' if kind=='identity' else 'a c r t x y'+(' s z' if kind=='compose' else '')
    specification=graph(kind)
    pr=lambda x,y:predicate(kind,x,y)
    bounds=lambda x,y:both(mem(x,a),mem(y,c))
    cond=lambda x,y:both(bounds(x,y),pr(x,y))
    formula=lambda x,y:eq(pi('t',x,y),cond(x,y))
    spec=forall('xy',formula('x','y'))
    hr=p.assume(specification)
    relation,law=p.split(rel('t',a,c),spec,hr)
    p.pub(kind+'_rel',p.ded(relation,hr),imp(specification,rel('t',a,c)))
    def publish(suffix,result,goal,*premises):
        pre=[hr]+[h for h,_ in premises]
        p.pub(kind+'_'+suffix,p.ded(result,*pre),arrow(specification,*[f for _,f in premises],goal))
    inst=p.app(law,'x','y')
    publish('iff',inst,formula('x','y'))
    edge=pi('t','x','y'); hx=mem('x',a);hy=mem('y',c);test=pr('x','y')
    he=p.assume(edge)
    left=p.left(edge,cond('x','y'),inst,he)
    hbounds,ht=p.split(bounds('x','y'),test,left)
    l,r=p.split(hx,hy,hbounds)
    publish('left',l,hx,(he,edge));publish('right',r,hy,(he,edge));publish('elim',ht,test,(he,edge))
    def intro(x,y,hx,hy,ht):
        b=p.pair(mem(x,a),mem(y,c),hx,hy)
        return p.right(pi('t',x,y),cond(x,y),p.app(law,x,y),p.pair(bounds(x,y),pr(x,y),b,ht))
    ux=p.assume(hx);uy=p.assume(hy);ut=p.assume(test)
    publish('intro',intro('x','y',ux,uy,ut),edge,(ux,hx),(uy,hy),(ut,test))
    if kind=='identity':
        publish('diagonal',intro('x','x',ux,ux,p.step('ax_eq_refl','x')),pi('t','x','x'),(ux,hx))
        eql=p.app(p.step('ax_eq_sym','x','y'),ht)
        publish('symmetric',intro('y','x',r,l,eql),pi('t','y','x'),(he,edge))
    if kind=='compose':
        fst=pi('r','x','z');snd=pi('s','z','y');hfst=p.assume(fst);hsnd=p.assume(snd)
        mid=p.intro('z',both(fst,snd),'z',p.pair(fst,snd,hfst,hsnd))
        publish('via',intro('x','y',ux,uy,mid),edge,(ux,hx),(uy,hy),(hfst,fst),(hsnd,snd))
        h1,h2=p.split(fst,snd,p.open(ht,'z'))
        publish('dom',p.close(ht,'z',p.intro('z',fst,'z',h1)),ex('z',fst),(he,edge))
        publish('range',p.close(ht,'z',p.intro('z',snd,'z',h2)),ex('z',snd),(he,edge))
    if kind in ('restrict','inverse'):
        hx2=pi('r','y','x') if kind=='restrict' else pi('r','x','y')
        ux2=p.assume(mem('y',a));uy2=p.assume(mem('x',c));ut2=p.assume(hx2)
        sym=allq('u',allq('v',imp(pi('r','u','v'),pi('r','v','u'))))
        hs=p.assume(sym)
        derived=p.app(hs,'x','y',ht) if kind=='restrict' else p.app(hs,'y','x',ht)
        publish('reverse',intro('y','x',ux2,uy2,derived),pi('t','y','x'),(hs,sym),(he,edge),(ux2,mem('y',a)),(uy2,mem('x',c)))
    p.save(params)



def inclusion(r,s):return forall('uv',imp(pi(r,'u','v'),pi(s,'u','v')))
def symmetric(r):return forall('uv',imp(pi(r,'u','v'),pi(r,'v','u')))
def antisym(r):return forall('uv',arrow(pi(r,'u','v'),pi(r,'v','u'),eq('u','v')))
def transitive(r):return forall('uvw',arrow(pi(r,'u','v'),pi(r,'v','w'),pi(r,'u','w')))
def irrefl(r):return allq('u',imp(pi(r,'u','u'),'False'))
def reflexive(r,a):return allq('u',imp(mem('u',a),pi(r,'u','u')))
def asym(r):return forall('uv',arrow(pi(r,'u','v'),pi(r,'v','u'),'False'))
def total(r,a):return allq('u',imp(mem('u',a),ex('v',pi(r,'u','v'))))

def properties():
    p=Proof('properties')
    x,y,z=pi('r','x','y'),pi('r','y','x'),pi('r','y','z')
    xx=pi('r','x','x');yy=pi('r','y','y')
    sy=symmetric('r'); an=antisym('r'); tr=transitive('r');ir=irrefl('r');rf=reflexive('r','a');ar=asym('r')
    ma=mem('x','a')
    def pub(n,pre,g,f):return finish(p,n,pre,g,f)
    pub('reflexive_at',[rf,ma],xx,lambda h,k:p.app(h,'x',k))
    pub('symmetric_at',[sy,x],y,lambda h,k:p.app(h,'x','y',k))
    pub('antisymmetric_at',[an,x,y],eq('x','y'),lambda h,k,l:p.app(h,'x','y',k,l))
    pub('transitive_at',[tr,x,z],pi('r','x','z'),lambda h,k,l:p.app(h,'x','y','z',k,l))
    pub('irreflexive_at',[ir,xx],'False',lambda h,k:p.app(h,'x',k))
    pub('asymmetric_at',[ar,x,y],'False',lambda h,k,l:p.app(h,'x','y',k,l))
    pub('symmetric_iff',[sy],eq(x,y),lambda h:p.step('iff_intro',p.app(h,'x','y'),p.app(h,'y','x')))
    pub('symmetric_antisymmetric_diag',[sy,an,x],eq('x','y'),lambda h,k,l:p.app(k,'x','y',l,p.app(h,'x','y',l)))
    pub('sym_trans_left_loop',[sy,tr,x],xx,lambda h,k,l:p.app(k,'x','y','x',l,p.app(h,'x','y',l)))
    pub('sym_trans_right_loop',[sy,tr,x],yy,lambda h,k,l:p.app(k,'y','x','y',p.app(h,'x','y',l),l))
    pub('sym_trans_fork',[sy,tr,x,pi('r','x','z')],z,lambda h,k,l,m:p.app(k,'y','x','z',p.app(h,'x','y',l),m))
    pub('sym_trans_join',[sy,tr,x,pi('r','z','y')],pi('r','x','z'),lambda h,k,l,m:p.app(k,'x','y','z',l,p.app(h,'z','y',m)))
    def asym_ir(h):
        a=p.assume(xx)
        return p.gen('x',p.ded(p.app(h,'x','x',a,a),a))
    pub('asymmetric_irreflexive',[ar],ir,asym_ir)
    def tr_asym(h,k):
        a=p.assume(x);b=p.assume(y)
        return p.gen('x',p.gen('y',p.ded(p.app(k,'x',p.app(h,'x','y','x',a,b)),a,b)))
    pub('trans_irrefl_asymmetric',[tr,ir],ar,tr_asym)
    def as_anti(h):
        a=p.assume(x);b=p.assume(y)
        return p.gen('x',p.gen('y',p.ded(p.step('exfalso',p.app(h,'x','y',a,b),eq('x','y')),a,b)))
    pub('asymmetric_antisymmetric',[ar],an,as_anti)
    def ref_total(h):
        a=p.assume(ma)
        return p.gen('x',p.ded(p.intro('v',pi('r','x','v'),'x',p.app(h,'x',a)),a))
    pub('reflexive_total',[rf],total('r','a'),ref_total)
    def ref_sub(h,k):
        a=p.assume(ma)
        return p.gen('x',p.ded(p.app(k,'x',p.app(h,'x',a)),a))
    pub('reflexive_subset',[subset('a','b'),reflexive('r','b')],rf,ref_sub)
    pub('trans_chain',[tr,x,z,pi('r','z','w')],pi('r','x','w'),lambda h,k,l,m:p.app(h,'x','z','w',p.app(h,'x','y','z',k,l),m))
    p.save('a b r x y z w')


def containment():
    p=Proof('inclusion')
    x=pi('r','x','y');y=pi('s','x','y');rs=inclusion('r','s');st=inclusion('s','t')
    def gen(h):return p.gen('x',p.gen('y',h))
    h=p.assume(x)
    p.pub('inclusion_refl',gen(p.ded(h,h)),inclusion('r','r'))
    finish(p,'inclusion_mp',[rs,x],y,lambda k,l:p.app(k,'x','y',l))
    finish(p,'inclusion_trans',[rs,st],inclusion('r','t'),lambda k,l:gen(p.ded(p.app(l,'x','y',p.app(k,'x','y',h)),h)))
    finish(p,'inclusion_iff',[rs,inclusion('s','r')],eq(x,y),lambda k,l:p.step('iff_intro',p.app(k,'x','y'),p.app(l,'x','y')))
    def sub(hs):
        a,b=p.split(mem('bp','r'),kp('x','y','bp'),p.open(h,'bp'))
        pair=p.pair(mem('bp','s'),kp('x','y','bp'),p.app(hs,'bp',a),b)
        ey=p.intro('bp',both(mem('bp','s'),kp('x','y','bp')),'bp',pair)
        return gen(p.ded(p.close(h,'bp',ey),h))
    finish(p,'subset_inclusion',[subset('r','s')],rs,sub)
    def inherits(k,l):
        xx=p.assume(pi('r','x','x'))
        return p.gen('x',p.ded(p.app(l,'x',p.app(k,'x','x',xx)),xx))
    finish(p,'irreflexive_inclusion',[rs,irrefl('s')],irrefl('r'),inherits)
    def mono(k,l):
        a=p.assume(mem('x','a'))
        return p.gen('x',p.ded(p.app(k,'x','x',p.app(l,'x',a)),a))
    finish(p,'reflexive_inclusion',[rs,reflexive('r','a')],reflexive('s','a'),mono)
    for prop,name in ((antisym,'antisymmetric'),(asym,'asymmetric')):
        def inherit(k,l):
            a=p.assume(pi('r','y','x'))
            return gen(p.ded(p.app(l,'x','y',p.app(k,'x','y',h),p.app(k,'y','x',a)),h,a))
        finish(p,name+'_inclusion',[rs,prop('s')],prop('r'),inherit)
    for rev,name in ((False,'dom'),(True,'range')):
        def mono_proj(k,h1,h2):
            x,y=('y','x') if rev else ('x','y')
            a=p.assume(mem('x','d'))
            b=p.left(mem('x','d'),ex('y',pi('r',x,y)),p.app(h1,'x'),a)
            step=p.app(k,x,y,p.open(b,'y'))
            c=p.close(b,'y',p.intro('y',pi('s',x,y),'y',step))
            return p.gen('x',p.ded(p.right(mem('x','e'),ex('y',pi('s',x,y)),p.app(h2,'x'),c),a))
        finish(p,name+'_mono',[rs,proj(rev,'r','d'),proj(rev,'s','e')],subset('d','e'),mono_proj)
    p.save('r s t a x y d e')



def algebra():
    p=Proof('algebra')
    a=pi('r','x','u'); b=pi('s','u','v'); c=pi('t','v','y')
    ab=ex('u',both(a,b)); bc=ex('v',both(b,c))
    lhs=ex('v',both(ab,c)); rhs=ex('u',both(a,bc))
    def iff(name,left,right,forward,backward):
        h=p.assume(left); l=p.ded(forward(h),h)
        h=p.assume(right); r=p.ded(backward(h),h)
        p.pub(name,p.step('iff_intro',l,r),eq(left,right))
    def associate(h):
        e,c0=p.split(ab,c,p.open(h,'v'))
        a0,b0=p.split(a,b,p.open(e,'u'))
        hbc=p.intro('v',both(b,c),'v',p.pair(b,c,b0,c0))
        outer=p.intro('u',both(a,bc),'u',p.pair(a,bc,a0,hbc))
        return p.close(h,'v',p.close(e,'u',outer))
    def unassociate(h):
        a0,e=p.split(a,bc,p.open(h,'u'))
        b0,c0=p.split(b,c,p.open(e,'v'))
        hab=p.intro('u',both(a,b),'u',p.pair(a,b,a0,b0))
        outer=p.intro('v',both(ab,c),'v',p.pair(ab,c,hab,c0))
        return p.close(h,'u',p.close(e,'v',outer))
    iff('compose_assoc',lhs,rhs,associate,unassociate)
    left=pi('r','y','u');right=pi('s','u','x')
    def swap(h,l,r):
        hl,hr=p.split(l,r,p.open(h,'u'))
        return p.close(h,'u',p.intro('u',both(r,l),'u',p.pair(r,l,hr,hl)))
    iff('inverse_compose',ex('u',both(left,right)),ex('u',both(right,left)),lambda h:swap(h,left,right),lambda h:swap(h,right,left))
    for rev in (True,False):
        mid=pi('r','x','u') if rev else pi('r','u','y')
        v='y' if rev else 'x';same=eq('u',v)
        target=pi('r','x','y')
        def forward(h):
            he,hm=p.split(same,mid,p.open(h,'u'))
            out=p.rewrite(he,hm)
            if not rev:out=p.rewrite(he,out)
            return p.close(h,'u',out)
        def backward(h):
            refl=p.step('ax_eq_refl',v)
            return p.intro('u',both(same,mid),v,p.pair(eq(v,v),target,refl,h))
        iff('compose_identity_'+('right' if rev else 'left'),ex('u',both(same,mid)),target,forward,backward)
    def comp_mono(l,r,h):
        a,b=p.split(pi('r','x','u'),pi('s','u','y'),p.open(h,'u'))
        a1,b1=p.app(l,'x','u',a),p.app(r,'u','y',b)
        f,g=pi('t','x','u'),pi('q','u','y')
        e=p.intro('u',both(f,g),'u',p.pair(f,g,a1,b1))
        return p.close(h,'u',e)
    src=predicate('compose','x','y');dst=predicate('compose','x','y','t','q')
    finish(p,'compose_mono',[inclusion('r','t'),inclusion('s','q'),src],dst,comp_mono)
    def square(h,k):
        a,b=p.split(pi('r','x','u'),pi('r','u','y'),p.open(k,'u'))
        return p.close(k,'u',p.app(h,'x','u','y',a,b))
    finish(p,'compose_transitive',[transitive('r'),predicate('compose','x','y','r','r')],pi('r','x','y'),square)
    p.save('r s t q x y')

if __name__ == '__main__':
    projections(False)
    projections(True)
    for kind in ('identity', 'inverse', 'restrict', 'compose'):
        graph_laws(kind)
    properties()
    containment()
    algebra()
