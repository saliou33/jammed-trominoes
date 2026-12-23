"""Figure: a window of the repeating packing that covers less than 3/5 of the plane. plane.py W WORDFILE SHARE OUT"""
import sys, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt; from matplotlib.patches import FancyBboxPatch
W = int(sys.argv[1]); w = open(sys.argv[2]).read().strip(); L = len(w); R, C = 30, 48; INK = '#1d2433'
fig, ax = plt.subplots(figsize=(12, 8.3), facecolor='white')
for i in range(R+1): ax.plot([0, C], [i, i], color='#e1e5ec', lw=.5, zorder=0)
for i in range(C+1): ax.plot([i, i], [0, R], color='#e1e5ec', lw=.5, zorder=0)
for r in range(-3, R): 
    for c in range(-3, C):
        k = w[(c + W*r) % L]
        if k in 'HV':
            a, b, col = (3, 1, '#2f6fb0') if k == 'H' else (1, 3, '#e09a3e')
            p = FancyBboxPatch((c+.13, r+.13), a-.26, b-.26, boxstyle='round,pad=0.05,rounding_size=.12', facecolor=col, edgecolor='none'); ax.add_patch(p); p.set_clip_on(True)
ax.set_xlim(0, C); ax.set_ylim(R, 0); ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
for s in ax.spines.values(): s.set_color(INK); s.set_linewidth(1.3)
fig.suptitle(f'No further 1 × 3 piece fits, yet only {sys.argv[3]} of the plane is covered', fontsize=16, color=INK, x=.02, ha='left', y=.985)
fig.text(.02, .925, 'Since 1995 the smallest possible share was conjectured to be 3/5 = 60 %', fontsize=12, color='#566074')
fig.tight_layout(rect=(0, 0, 1, .93)); fig.savefig(sys.argv[4], dpi=170)
