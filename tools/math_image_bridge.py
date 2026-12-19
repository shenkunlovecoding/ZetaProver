"""Bridge the expanded schemas to the original ZF relation module."""
from math_image import pair, mem, eq, image, edge, fiber, render
from math_image_laws import Images
from math_image_maps import single
from math_image_space import function


def bridge():
    m = Images('relation',False)
    m.lines += ['import rel = "../../../set/relation.zp"',
                'term Function = $rel::Function', 'term PairIn = $rel::PairIn',
                f'term InjectiveGraph = λr. {render(single("r",False))}',
                f'term SingleValued = λr. {render(single("r",True))}']
    fn = m.assume(function('r','a','b'))
    rel = m.proj(fn,0)
    e1 = m.assume(edge('r','x','y'))
    e2 = m.assume(edge('r','x','z'))
    def bounds(h,y):
        return m.step(pair(mem('x','a'),mem(y,'b')),'specialize',
                      '@rel::pairin_endpoints','r','a','b','x',y,rel,h)
    ends = bounds(e1,'y')
    xa,yb = m.split(ends)
    zb = m.proj(bounds(e2,'z'),1)
    same = m.step(eq('y','z'),'specialize','@rel::function_value_unique',
                  'r','a','b','x','y','z',fn,e1,e2,yb,zb)
    unique = m.gen('y',m.gen('z',m.gen('x',m.intro(same,e1,e2))))
    m.publish('function_single_valued',unique,fn)
    i = m.img('c','i')
    xc = m.assume(mem('x','c'))
    m.pub('function_intro',m.put(i,xc,e1,yb),fn,i,xc,e1)
    pre = m.assume(image('r','c','a','j',True))
    yc = m.assume(mem('y','c'))
    w = m.exists(fiber('r','c','x',True),'y',m.conj(yc,e1))
    m.publish('preimage_function_intro',m.spec(pre,'x',m.conj(xa,w)),fn,pre,yc,e1)
    xj = m.assume(mem('x','j'))
    v = m.proj(m.spec(pre,'x',xj),1)
    zc,ez = m.split(m.open(v,'other'))
    same = m.apply(unique,'other','y','x',ez,e1)
    y_c = m.step(mem('y','c'),'rewrite',same,zc)
    m.publish('preimage_function_elim',m.close(v,'other',y_c),fn,pre,xj,e1)
    inj = m.assume(single('r',False))
    yi = m.assume(mem('y','i'))
    v = m.proj(m.spec(i,'y',yi),1)
    zc,ez = m.split(m.open(v,'z'))
    same = m.apply(inj,'z','x','y',ez,e1)
    x_c = m.step(mem('x','c'),'rewrite',same,zc)
    m.pub('injective_elim',m.close(v,'z',x_c),inj,i,yi,e1)
    m.save()
