#!/usr/bin/env python3
"""Tiny independent checker for layouts: check.py FILE...  (letters = pieces, '.' = empty cell)
Checks that every piece is a tromino of the right shape (folder name: straight or L) and that no further one fits."""
import sys, os
from itertools import product

def shapes(kind):
    if kind == 'straight': return [((0, 0), (0, 1), (0, 2)), ((0, 0), (1, 0), (2, 0))]
    sq = [(0, 0), (0, 1), (1, 0), (1, 1)]
    return [tuple(c for c in sq if c != miss) for miss in sq]

def check(path):
    kind = os.path.basename(os.path.dirname(os.path.abspath(path)))
    g = [l.strip() for l in open(path) if l.strip() and l[0] != '#']; n, m = len(g), len(g[0])
    assert all(len(r) == m for r in g)
    where = [[tuple((r + a, c + b) for a, b in s) for r, c in product(range(n), range(m))
              if all(0 <= r + a < n and 0 <= c + b < m for a, b in s)] for s in shapes(kind)]
    slots = {frozenset(p) for w in where for p in w}
    # connected groups of equal letters must be exactly one piece each
    seen, pieces = set(), 0
    for r, c in product(range(n), range(m)):
        if g[r][c] == '.' or (r, c) in seen: continue
        comp, todo = {(r, c)}, [(r, c)]
        while todo:
            x, y = todo.pop()
            for q in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
                if 0 <= q[0] < n and 0 <= q[1] < m and g[q[0]][q[1]] == g[r][c] and q not in comp: comp.add(q); todo.append(q)
        assert frozenset(comp) in slots, f'{path}: not a piece at {(r, c)}'
        seen |= comp; pieces += 1
    for s in slots: assert any(g[r][c] != '.' for r, c in s), f'{path}: room left at {sorted(s)}'
    return kind, n, m, pieces

if __name__ == '__main__':
    for f in sys.argv[1:]: print(*check(f))
