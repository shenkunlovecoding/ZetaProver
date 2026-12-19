"""The full function set B^A, built in ZF without choice."""
from math_image import (Module, edge, fiber, pair, imp, mem, ex, all_, eq, subset,
                        ordered, render, empty)
from math_image_laws import Images


def coordinates(a,b,p):
    return ex('rx',pair(mem('rx',a),ex('ry',pair(mem('ry',b),ordered('rx','ry',p)))))


def relation(f,a,b): return all_('rp',imp(mem('rp',f),coordinates(a,b,'rp')))
def cart(a,b,c): return all_('rp',eq(mem('rp',c),coordinates(a,b,'rp')))
def power(c,p): return all_('g',eq(mem('g',p),subset('g',c)))


def function(f,a,b):
    def value(y): return pair(mem(y,b),edge(f,'ux',y))
    only = all_('uz',imp(value('uz'),eq('uz','uy')))
    total = all_('ux',imp(mem('ux',a),ex('uy',pair(value('uy'),only))))
    return pair(relation(f,a,b),total)


def surjection(f,a,b):
    return pair(function(f,a,b),all_('sy',imp(mem('sy',b),fiber(f,a,'sy'))))


def space(a,b,s): return all_('f',eq(mem('f',s),function('f',a,b)))


def graph_subset(m,prod,fun):
    rel = m.proj(fun,0)
    hp = m.assume(mem('t','f'))
    coord = m.apply(rel,'t',hp)
    return m.subset('t',hp,m.spec(prod,'t',coord))


def existence():
    m = Module('space_exists')
    m.lines += ['import cp = "../../../set/cartesian.zp"',
                f'term FunctionSpace = λa. λb. λs. {render(space("a","b","s"))}']
    products = m.step(ex('z',cart('a','b','z')),'specialize','@cp::cartesian_exists','a','b')
    prod = m.open(products,'c')
    powers = m.step(ex('z',power('c','z')),'ax_power','c')
    pw = m.open(powers,'p')
    sep = m.separate('p','f',function('f','a','b'))
    cut = m.open(sep,'out')
    f = m.assume(mem('f','out'))
    fn = m.assume(function('f','a','b'))
    fwd = m.intro(m.proj(m.spec(cut,'f',f),1),f)
    sub = graph_subset(m,prod,fn)
    eligible = m.spec(pw,'f',sub)
    back = m.intro(m.spec(cut,'f',m.conj(eligible,fn)),fn)
    iff = m.iff(fwd,back)
    prop = m.step(space('a','b','out'),'generalize_as',f'(λf. {render(iff.p)})','f',iff)
    result = m.exists(ex('z',space('a','b','z')),'out',prop)
    for witness,var in [(sep,'out'),(powers,'p'),(products,'c')]:
        result = m.close(witness,var,result)
    m.publish('space_exists',result)
    m.save()


def laws():
    m = Images('space',False)
    h = m.assume(space('a','b','s'))
    f = m.assume(mem('f','s'))
    fn = m.assume(function('f','a','b'))
    prod = m.assume(cart('a','b','c'))
    pw = m.assume(power('c','p'))
    m.publish('space_mem_iff',m.apply(h,'f'),h)
    m.publish('space_intro',m.spec(h,'f',fn),h,fn)
    fun = m.spec(h,'f',f)
    m.publish('space_elim',fun,h,f)
    m.publish('space_relation',m.proj(fun,0),h,f)
    m.publish('space_graph_subset',graph_subset(m,prod,fn),prod,fn)
    m.publish('space_power_subset',m.subset('f',f,m.spec(pw,'f',graph_subset(m,prod,fun))),h,prod,pw)
    k = m.assume(space('a','b','j'))
    g = m.assume(mem('f','j'))
    a = m.intro(m.spec(k,'f',fun),f)
    b = m.intro(m.spec(h,'f',m.spec(k,'f',g)),g)
    m.publish('space_unique',m.ext('s','j','f',a,b),h,k)
    x = m.assume(mem('x','a'))
    val = m.apply(m.proj(fun,1),'x',x)
    w = m.open(val,'y')
    pair_y = m.proj(w,0)
    yb = m.proj(pair_y,0)
    exists_y = m.exists(fiber('f','b','x',True),'y',pair_y)
    m.publish('space_total',m.close(val,'y',exists_y),h,f,x)
    no_y = m.assume(empty('b'))
    absurd = m.close(val,'y',m.apply(no_y,'y',yb))
    m.publish('space_empty_codomain',m.subset('f',f,absurd),h,x,no_y)
    m.save()


if __name__ == '__main__':
    existence()
    laws()
