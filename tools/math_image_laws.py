"""Pointwise set laws for bounded direct and inverse images."""
from math_image import (Module, image, graph, pair, imp, either, mem, eq, subset,
                        operation, diff, inhabited, empty)


class Images(Module):
    def __init__(self,name,rev):
        self.rev = rev
        self.prefix = 'preimage_' if rev else 'image_'
        super().__init__(self.prefix+name)

    def pub(self,name,*args): self.publish(self.prefix+name,*args)
    def img(self,a,i,b='b',r='r'): return self.assume(image(r,a,b,i,self.rev))
    def take(self,h,y): return self.split(self.spec(h,y.p[0],y))
    def put(self,h,source,edge_fact,target):
        y = target.p[0]
        pred = self.apply(h,y)
        w = self.exists(pred.p[1][1],source.p[0],self.conj(source,edge_fact))
        return self.via(pred,self.conj(target,w))
    def branch(self,h,left,right):
        a,b,_ = h.p
        return self.ax(left.p[1],'or_elim',[a,b,left.p[1]],h,left,right)
    def inj(self,a,b,h):
        return self.ax(either(a,b),'or_intro_'+('left' if h.p == a else 'right'),[a,b],h)
    def ext(self,a,b,x,h,k):
        both = self.gen(x,self.iff(h,k))
        ext = self.step(None,'ax_ext',a,b)
        norm = self.step(imp(both.p,eq(a,b)),'normalize',ext)
        return self.apply(norm,both)


def monotone(rev):
    m = Images('order',rev)
    i,j = m.img('a','i'),m.img('c','j')
    y = m.assume(mem('y','i'))
    bound,w = m.take(i,y)
    x,r = m.split(m.open(w,'x'))
    for label,domain,target,relation in [('mono',1,0,0),('bound_mono',0,1,0),
                                          ('relation_mono',0,0,1),('joint_mono',1,1,1)]:
        dest = j if label=='mono' else m.img('c' if domain else 'a','j','d' if target else 'b','q' if relation else 'r')
        hyps = [i,dest]
        a,b,e = x,bound,r
        if domain:
            hyps.append(m.assume(subset('a','c')))
            a = m.apply(hyps[-1],'x',x)
        if target:
            hyps.append(m.assume(subset('b','d')))
            b = m.apply(hyps[-1],'y',bound)
        if relation:
            hyps.append(m.assume(subset('r','q')))
            p,k = m.split(m.open(r,'g'))
            pg = m.apply(hyps[-1],'g',p)
            e = m.close(r,'g',m.exists(graph('q','x','y',rev),'g',m.conj(pg,k)))
        m.pub(label,m.subset('y',y,m.close(w,'x',m.put(dest,a,e,b))),*hyps)
    same = m.img('a','j')
    yj = m.assume(mem('y','j'))
    f = m.intro(m.spec(same,'y',m.spec(i,'y',y)),y)
    g = m.intro(m.spec(i,'y',m.spec(same,'y',yj)),yj)
    m.pub('unique',m.ext('i','j','y',f,g),i,same)
    ha = m.assume(empty('a'))
    no = m.close(w,'x',m.apply(ha,'x',x))
    m.pub('empty_source',m.subset('y',y,no),i,ha)
    hb = m.assume(empty('b'))
    m.pub('empty_bound',m.subset('y',y,m.apply(hb,'y',bound)),i,hb)
    hr = m.assume(empty('r'))
    p = m.proj(m.open(r,'g'),0)
    no = m.close(w,'x',m.close(r,'g',m.apply(hr,'g',p)))
    m.pub('empty_relation',m.subset('y',y,no),i,hr)
    inhabited_i = m.assume(inhabited('i'))
    y0 = m.open(inhabited_i,'y')
    b0,w0 = m.take(i,y0)
    x0,r0 = m.split(m.open(w0,'x'))
    for name,proj in [('source',m.close(w0,'x',m.exists(inhabited('a'),'x',x0))),
                      ('bound',m.exists(inhabited('b'),'y',b0)),
                      ('relation',m.close(w0,'x',m.close(r0,'g',m.exists(inhabited('r'),'g',m.proj(m.open(r0,'g'),0)))))]:
        m.pub('inhabited_'+name,m.close(inhabited_i,'y',proj),i,inhabited_i)
    m.save()


def sets(rev):
    m = Images('sets',rev)
    i,j,k = m.img('a','i'),m.img('c','j'),m.img('d','k')
    ya,yc,yd = [m.assume(mem('y',u)) for u in 'ijk']
    xm,xn = mem('x','a'),mem('x','c')
    yi,yj = ya.p,yc.p
    union,inter,minus = [m.assume(operation('a','c','d',op)) for op in (either,pair,diff)]
    b,w = m.take(k,yd)
    x,r = m.split(m.open(w,'x'))
    cases = m.spec(union,'x',x)
    xa,xc = m.assume(xm),m.assume(xn)
    left = m.intro(m.inj(yi,yj,m.put(i,xa,r,b)),xa)
    right = m.intro(m.inj(yi,yj,m.put(j,xc,r,b)),xc)
    fwd = m.intro(m.close(w,'x',m.branch(cases,left,right)),yd)
    back = []
    for h,z in ((i,ya),(j,yc)):
        by,wx = m.take(h,z)
        u,e = m.split(m.open(wx,'x'))
        xd = m.spec(union,'x',m.inj(xm,xn,u))
        back.append(m.intro(m.close(wx,'x',m.put(k,xd,e,by)),z))
    case = m.assume(either(yi,yj))
    revdir = m.intro(m.branch(case,*back),case)
    m.pub('union',m.gen('y',m.iff(fwd,revdir)),i,j,k,union)
    both = m.spec(inter,'x',x)
    u,v = m.split(both)
    both_y = m.close(w,'x',m.conj(m.put(i,u,r,b),m.put(j,v,r,b)))
    m.pub('inter_mem',both_y,i,j,k,inter,yd)
    out = m.assume(operation('i','j','l',pair))
    m.pub('inter_subset',m.subset('y',yd,m.spec(out,'y',both_y)),i,j,k,inter,out)
    ua = m.proj(m.spec(minus,'x',x),0)
    m.pub('diff_subset',m.subset('y',yd,m.close(w,'x',m.put(i,ua,r,b))),i,k,minus)
    diff_y = m.assume(diff(yi,yj))
    h,nj = m.split(diff_y)
    by,wx = m.take(i,h)
    u,e = m.split(m.open(wx,'x'))
    nc = m.intro(m.apply(nj,m.put(j,xc,e,by)),xc)
    xd = m.spec(minus,'x',m.conj(u,nc))
    m.pub('diff_intro',m.close(wx,'x',m.put(k,xd,e,by)),i,j,k,minus,diff_y)
    # Restricting the target distributes over all Boolean binary operators.
    for op,label in ((pair,'inter'),(either,'union'),(diff,'diff')):
        ja = m.img('a','j','c')
        ka = m.img('a','k','d')
        b1,w1 = m.take(ka,yd)
        a1,w2 = m.take(i,ya)
        c1,w3 = m.take(ja,yc)
        d = m.assume(operation('b','c','d',op))
        decomp = m.spec(d,'y',b1)
        goal = m.assume(op(yi,yj))
        if op is either:
            hb,hc = m.assume(a1.p),m.assume(c1.p)
            left = m.intro(m.inj(yi,yj,m.spec(i,'y',m.conj(hb,w1))),hb)
            right = m.intro(m.inj(yi,yj,m.spec(ja,'y',m.conj(hc,w1))),hc)
            f = m.branch(decomp,left,right)
            def lift(member,wt,hyp):
                bound = m.spec(d,'y',m.inj(a1.p,c1.p,member))
                return m.intro(m.spec(ka,'y',m.conj(bound,wt)),hyp)
            g = m.branch(goal,lift(a1,w2,ya),lift(c1,w3,yc))
        else:
            ba,bc = m.split(decomp)
            y1 = m.spec(i,'y',m.conj(ba,w1))
            y2 = m.spec(ja,'y',m.conj(bc,w1)) if op is pair else m.intro(m.apply(bc,c1),yc)
            f = m.conj(y1,y2)
            u,v = m.split(goal)
            aa,ww = m.take(i,u)
            if op is pair:
                cc = m.proj(m.spec(ja,'y',v),0)
            else:
                hc = m.assume(c1.p)
                cc = m.intro(m.apply(v,m.spec(ja,'y',m.conj(hc,ww))),hc)
            g = m.spec(ka,'y',m.conj(m.spec(d,'y',m.conj(aa,cc)),ww))
        m.pub('bound_'+label,m.gen('y',m.iff(m.intro(f,yd),m.intro(g,goal))),i,ja,ka,d)
    m.save()


if __name__=='__main__':
    for rev in (False,True):
        monotone(rev)
        sets(rev)
