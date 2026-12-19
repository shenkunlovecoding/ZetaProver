"""Materialize the M4 quotient projection and induced relations as ZF sets.

R and the source operations are supplied as sets of ordered pairs. Only the
graph construction needs first-order formulas; representative-independence
is separately proved in quotient/unary and quotient/binary.
"""
from pathlib import Path

from math_relation import Proof, allq, both, bounded_graph, eq, ex, kp, mem, pi


class QuotientGraph(Proof):
    prefix = 'quot_'
    directory = Path('math/order/quotient')

    def __init__(self, name):
        super().__init__(name, ['import cart = "../../../set/cartesian.zp"',
                                'import op = "../../../set/ordered_pair.zp"'])


def representative(i, block):
    members = both(mem('j0', 'a'), pi('r', i, 'j0'))
    return both(mem(i, 'a'), allq('j0', eq(mem('j0', block), members)))


def unary(source, target):
    value = both(pi('g', 'i', 'j'), representative('j', target))
    return ex('i', both(representative('i', source), ex('j', value)))


def binary(source, target):
    # source is the ordered pair of blocks; g maps pairs of elements to values.
    value = ex('j', both(pi('g', 'ij', 'j'), representative('j', target)))
    point = ex('ij', both(kp('i', 'l', 'ij'), value))
    second = ex('l', both(representative('l', 'd'), point))
    first = ex('i', both(representative('i', 'b'), second))
    return ex('b', ex('d', both(kp('b', 'd', source), first)))


if __name__ == '__main__':
    for name, domain, test, params in [
        ('projection_graph', 'a', representative, 'a q r'),
        ('unary_graph', 'q', unary, 'a q r g'),
        ('binary_graph', 's', binary, 'a q r g s'),
    ]:
        proof = QuotientGraph(name)
        bounded_graph(proof, domain, 'q', test)
        proof.save(params)
