"""Independently check a candidate's integer leaves and relabeling branches.

This is a convenience audit. It does not replace Lean's kernel check.
"""
import argparse
from collections import Counter
import json
from pathlib import Path

from search_certificates import Board

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('candidate',type=Path)
p.add_argument('--points',type=int,default=11)
a=p.parse_args()
data=json.loads(a.candidate.read_text())
shape=tuple(map(tuple,data['shape']))
assert sum(c+l for c,l in shape)==a.points
board=Board(a.points,shape,'pair')
want=set(board.B)
assert data['mask']==sum(1<<q for q in want)
def masks(node):
    xs={int(x):y for x,y in node['fixed'].items()}
    assert all(type(y) is bool for y in xs.values())
    return xs
def rewire(a,t):
    return sum(1<<q for p,q in enumerate(t) if a>>p&1)
def prove(node,fixed):
    assert masks(node)==fixed
    if 'rows' in node:
        margin=board.exact_margin(node['rows'],fixed)
        assert margin>0
        return 1,margin
    pivot=node['branch']
    assert pivot in want-board.known and pivot not in fixed
    wires=node['wires']
    domain={u for u,_ in wires}
    assert len(domain)==len(wires)>0 and pivot in domain
    assert domain<=want-board.known and not domain&fixed.keys()
    for u,permutation in wires:
        assert sorted(permutation)==list(range(a.points))
        assert rewire(u,permutation)==pivot
        assert {rewire(x,permutation) for x in want}==want
        assert {rewire(x,permutation) for x in board.known}==board.known
        assert {rewire(x,permutation):v for x,v in fixed.items()}==fixed
    n,l=prove(node['zero'],fixed|{u:False for u in domain})
    m,r=prove(node['one'],fixed|{pivot:True})
    return n+m,min(l,r)
num,margin=prove(data['tree'],masks(data['tree']))
print(f'exact audit: {num} leaves; smallest integer gap {margin}')
