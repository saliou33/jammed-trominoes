"""Figure: two jammed boards. boards.py straight/N.txt L/N.txt OUT"""
import sys, os, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')); import check
INK, BG = '#1d2433', '#ffffff'; COL = {'h': '#2f6fb0', 'v': '#e09a3e', 0: '#2f6fb0', 1: '#e09a3e', 2: '#4f9d8a', 3: '#b9536a'}
def outline(cells, g):
    """boundary of a cell set, shrunk by g, as one polygon (all trominoes are simply connected)"""
    S = set(cells); ed = {}
    for r, c in S:
        for (a, b, dr, dc) in ((( r, c), (r, c+1), -1, 0), ((r, c+1), (r+1, c+1), 0, 1), ((r+1, c+1), (r+1, c), 1, 0), ((r+1, c), (r, c), 0, -1)):
            if (r+dr, c+dc) not in S: ed[a] = b
    p = [next(iter(ed))]
    while ed[p[-1]] != p[0]: p.append(ed[p[-1]])
    p = [p[i] for i in range(len(p)) if (p[i][0]-p[i-1][0], p[i][1]-p[i-1][1]) != (p[(i+1) % len(p)][0]-p[i][0], p[(i+1) % len(p)][1]-p[i][1])]
    out = []
    for i, (r, c) in enumerate(p): # clockwise walk: the inside is on the right hand
        d1 = (r-p[i-1][0], c-p[i-1][1]); q = p[(i+1) % len(p)]; d2 = (q[0]-r, q[1]-c); s = lambda x: (x > 0) - (x < 0)
        n1, n2 = (s(d1[1]), -s(d1[0])), (s(d2[1]), -s(d2[0])); out.append((c + g*(n1[1]+n2[1]), r + g*(n1[0]+n2[0])))
    return out
def draw(ax, path):
    kind, n, m, k = check.check(path); g = [l.strip() for l in open(path) if l.strip()]
    for i in range(n+1): ax.plot([0, m], [i, i], color='#d9dee6', lw=.6, zorder=0); ax.plot([i, i], [0, n], color='#d9dee6', lw=.6, zorder=0)
    seen = set()
    for r in range(n):
        for c in range(m):
            if g[r][c] == '.' or (r, c) in seen: continue
            comp, todo = {(r, c)}, [(r, c)]
            while todo:
                x, y = todo.pop()
                for q in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
                    if 0 <= q[0] < n and 0 <= q[1] < m and g[q[0]][q[1]] == g[r][c] and q not in comp: comp.add(q); todo.append(q)
            seen |= comp; rr = [x for x, _ in comp]; cc = [y for _, y in comp]
            if kind == 'straight': col = COL['h' if len(set(rr)) == 1 else 'v']
            else: miss = [(a, b) for a in (0, 1) for b in (0, 1) if (min(rr)+a, min(cc)+b) not in comp][0]; col = COL[miss[0]*2+miss[1]]
            ax.add_patch(Polygon(outline(comp, .09), closed=True, facecolor=col, edgecolor=col, lw=2.2, joinstyle='round'))
    ax.add_patch(Polygon([(0, 0), (m, 0), (m, n), (0, n)], closed=True, fill=False, edgecolor=INK, lw=1.4)); ax.set_xlim(-.1, m+.1); ax.set_ylim(n+.1, -.1); ax.set_aspect('equal'); ax.axis('off')
    name = 'straight trominoes' if kind == 'straight' else 'L-trominoes'
    ax.set_title(f'{n} × {m}: {k} {name}', fontsize=13, color=INK, loc='left', pad=8)
fig, ax = plt.subplots(1, 2, figsize=(12, 6.7), facecolor=BG); draw(ax[0], sys.argv[1]); draw(ax[1], sys.argv[2])
fig.suptitle('Jammed boards with the fewest pieces possible: not one more fits', fontsize=16, color=INK, x=.02, ha='left', y=.98)
fig.tight_layout(rect=(0, 0, 1, .96)); fig.savefig(sys.argv[3], dpi=170)
