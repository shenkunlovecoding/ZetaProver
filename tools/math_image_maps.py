"""Image calculus for relation composition, injections and surjections."""
from math_image import (graph, fiber, image, pair, imp, mem, ex, all_, eq, subset,
                        operation, diff, disjoint)
from math_image_laws import Images
from math_image_space import function, surjection


def composite(r,q,h,b,rev):
    # The middle set is the target bound of the first stage. Reverse traversal
    # uses the same two steps, with both graph orientations reversed.
    middle = ex('mid',pair(mem('mid',b),pair(graph(r,'src','mid',rev),graph(q,'mid','dst',rev))))
    return all_('src',all_('dst',eq(graph(h,'src','dst',rev),middle)))


def composition(rev):
    m = Images('composition',rev)
    comp = m.assume(composite('r','q','h','b',rev))
    i,j,k = m.img('a','i'),m.img('i','j','c','q'),m.img('a','k','c','h')
    yj,yk = [m.assume(mem('y',s)) for s in ('j','k')]
    c,w = m.take(j,yj)
    u,q = m.split(m.open(w,'z'))
    b,v = m.take(i,u)
    x,r = m.split(m.open(v,'x'))
    law = m.apply(comp,'x','y')
    mid = m.exists(law.p[1],'z',m.conj(b,m.conj(r,q)))
    h = m.via(law,mid)
    fwd = m.intro(m.close(w,'z',m.close(v,'x',m.put(k,x,h,c))),yj)
    c,w = m.take(k,yk)
    x,h = m.split(m.open(w,'x'))
    v = m.via(law,h)
    b,edges = m.split(m.open(v,'z'))
    r,q = m.split(edges)
    u = m.put(i,x,r,b)
    back = m.intro(m.close(w,'x',m.close(v,'z',m.put(j,u,q,c))),yk)
    m.pub('composition',m.ext('j','k','y',fwd,back),comp,i,j,k)
    m.save()


def single(r,rev):
    # For forward traversal this is left uniqueness (injectivity). For reverse
    # traversal it is ordinary right uniqueness (single-valuedness).
    p = imp(graph(r,'u1','v1',rev),imp(graph(r,'u2','v1',rev),eq('u1','u2')))
    return all_('u1',all_('u2',all_('v1',p)))


def cancellation(rev):
    m = Images('cancellation',rev)
    single_h = m.assume(single('r',rev))
    i,j,k = m.img('a','i'),m.img('c','j'),m.img('d','k')
    y = m.assume(mem('y','i'))
    z = m.assume(mem('y','j'))
    b,w = m.take(i,y)
    wx = m.open(w,'x')
    x,r = m.split(wx)
    v = m.proj(m.spec(j,'y',z),1)
    u,s = m.split(m.open(v,'z'))
    same = m.apply(single_h,'z','x','y',s,r)
    xc = m.step(mem('x','c'),'rewrite',same,u)
    d = m.assume(operation('a','c','d',pair))
    in_d = m.spec(d,'x',m.conj(x,xc))
    in_k = m.close(w,'x',m.close(v,'z',m.put(k,in_d,r,b)))
    m.pub('inter_intro_unique',in_k,single_h,i,j,k,d,y,z)
    dis = m.assume(disjoint('a','c'))
    no = m.close(w,'x',m.close(v,'z',m.apply(dis,'x',x,xc)))
    m.pub('disjoint_unique',m.gen('y',m.intro(no,y,z)),single_h,i,j,dis)
    diff_ac = m.assume(operation('a','c','d',diff))
    yk = m.assume(mem('y','k'))
    bound,f = m.take(k,yk)
    xd,rr = m.split(m.open(f,'x'))
    xa,nc = m.split(m.spec(diff_ac,'x',xd))
    xx = m.apply(single_h,'z','x','y',s,rr)
    xc = m.step(mem('x','c'),'rewrite',xx,u)
    nj = m.intro(m.close(v,'z',m.apply(nc,xc)),z)
    result = m.close(f,'x',m.conj(m.put(i,xa,rr,bound),nj))
    m.pub('diff_elim_unique',result,single_h,i,j,k,diff_ac,yk)
    # Converse after direct image is contained in the source under uniqueness.
    inverse = m.assume(image('r','i','c','j',not rev))
    xd = m.assume(mem('x','j'))
    e = m.proj(m.spec(inverse,'x',xd),1)
    yi,xy = m.split(m.open(e,'y'))
    xx = m.proj(m.spec(i,'y',yi),1)
    za,zy = m.split(m.open(xx,'z'))
    same = m.apply(single_h,'z','x','y',zy,xy)
    in_a = m.step(mem('x','a'),'rewrite',same,za)
    back = m.close(e,'y',m.close(xx,'z',in_a))
    m.pub('roundtrip_subset_unique',m.subset('x',xd,back),single_h,i,inverse)
    m.save()


def full():
    m = Images('maps',False)
    i = m.img('a','i')
    fn = m.assume(function('r','a','b'))
    onto = m.assume(surjection('r','a','b'))
    ya = m.assume(mem('y','b'))
    yi = m.assume(mem('y','i'))
    bound,w = m.take(i,yi)
    all_pre = m.proj(onto,1)
    exists = m.apply(all_pre,'y',ya)
    in_i = m.spec(i,'y',m.conj(ya,exists))
    m.pub('surjective_full',m.ext('i','b','y',m.intro(bound,yi),m.intro(in_i,ya)),i,onto)
    full = m.assume(subset('b','i'))
    pre = m.proj(m.spec(i,'y',m.apply(full,'y',ya)),1)
    covers = m.subset('y',ya,pre)
    m.pub('full_surjective',m.conj(fn,covers),i,fn,full)
    inv = m.assume(image('r','b','a','j',True))
    x = m.assume(mem('x','a'))
    xj = m.assume(mem('x','j'))
    val = m.apply(m.proj(fn,1),'x',x)
    val_y = m.proj(m.open(val,'y'),0)
    y,xy = m.split(val_y)
    goal = m.put(i,x,xy,y)
    image_exists = m.exists(fiber('r','i','x',True),'y',m.conj(goal,xy))
    m.pub('function_reaches_range',m.close(val,'y',image_exists),fn,i,x)
    pre_x = m.exists(fiber('r','b','x',True),'y',val_y)
    in_j = m.close(val,'y',m.spec(inv,'x',m.conj(x,pre_x)))
    xa = m.proj(m.spec(inv,'x',xj),0)
    m.publish('preimage_function_full',m.ext('j','a','x',m.intro(xa,xj),m.intro(in_j,x)),fn,inv)
    src = m.assume(subset('c','a'))
    part = m.img('c','k')
    reverse = m.assume(image('r','k','a','l',True))
    xc = m.assume(mem('x','c'))
    xa = m.apply(src,'x',xc)
    v = m.apply(m.proj(fn,1),'x',xa)
    y,xy = m.split(m.proj(m.open(v,'y'),0))
    target = m.put(part,xc,xy,y)
    part_w = m.exists(fiber('r','k','x',True),'y',m.conj(target,xy))
    vback = m.close(v,'y',m.spec(reverse,'x',m.conj(xa,part_w)))
    m.pub('function_roundtrip_superset',m.subset('x',xc,vback),fn,src,part,reverse)
    dest = m.assume(subset('c','b'))
    pull = m.assume(image('r','c','a','k',True))
    push = m.img('k','l')
    yc = m.assume(mem('y','c'))
    yb = m.apply(dest,'y',yc)
    v = m.apply(all_pre,'y',yb)
    xa,xy = m.split(m.open(v,'x'))
    source_w = m.exists(fiber('r','c','x',True),'y',m.conj(yc,xy))
    xk = m.spec(pull,'x',m.conj(xa,source_w))
    out = m.close(v,'x',m.put(push,xk,xy,yb))
    m.publish('preimage_surjective_roundtrip_superset',m.subset('y',yc,out),onto,dest,pull,push)
    m.save()


if __name__ == '__main__':
    for rev in (False,True):
        composition(rev)
        cancellation(rev)
    full()
