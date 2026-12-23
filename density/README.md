# How empty can a jammed plane be? (straight trominoes)

**Question.** Put straight trominoes on an endless board until no more fit. What is the smallest possible share of
covered cells? Goddard asked this in 1995, conjectured 3/5 and could prove at least 6/11 = 0.5454... The conjecture is
false: `../counterexample/w9_L177.txt` covers 35/59 = 0.5932. This folder gives a better lower bound.

**Result.** The covered share is at least **16053/28000 = 0.573321** (`cert_7_2.json.gz`), so at least 0.19110 pieces
per cell. In the words of USAMO 2002, problem 6: b(n) >= 0.19110 n^2 - O(n), where the olympiad asked for 1/7.

Check it (standard Python, whole numbers only; a few minutes, or seconds for the smaller one):

    python3 check_cert.py cert_7_2.json.gz      # 0.573321
    python3 check_cert.py cert_6_2.json.gz      # 0.569925

## Why the certificate proves the bound

1. Name every cell of a jammed packing: `e` empty with a covered cell above, `f` empty with an empty cell above,
   `T U W` top, middle, bottom of a vertical piece, `x y z` first, second, third cell of a horizontal piece.
2. Look at the packing through a strip K = 7 columns wide. A situation s says, for each column, how many empty cells
   end just above the row (0, 1, 2) or whether the next one or two cells are already covered. Filling the next row
   with a word w leads from s to t. `check_cert.py` lists every word allowed by the rules inside the strip. Pieces
   may stick out of the strip, so every real packing gives allowed words (and some impossible ones, which can only
   weaken the bound).
3. The certificate gives whole numbers pi (one per situation) and phi, a, b such that for each of the
   2,668,659 transitions: cost(w) + pi[t] - pi[s] >= B.
4. Add this up over all rows and all horizontal positions of the strip inside a huge square.
   - The pi terms telescope down each strip: only the two ends remain.
   - The phi terms compare how often a two-letter pattern occurs at place p and at place 0 of the strip. Over all
     positions these are the same occurrences, except near the border.
   - The a term is (vertical pieces) - (horizontal pieces), the b term is (pairs of empty cells one above the
     other) - (pairs side by side). Both change sign when the board is turned by a quarter turn (up to which cell of
     a pair is counted), so they cancel when the same sum is taken over the packing and its turned copy.
   What is left is M * (covered cells) >= B * (cells) - O(side). Hence covered share >= B / M.

## Files

| File | What |
|---|---|
| `check_cert.py` | the checker; shares no code with the search |
| `cert_*.json.gz` | certificates: strip width K, pattern length G |
| `bound.py`, `price.cpp` | search: linear programme over cycles, pricing by value iteration (K <= 6) |
| `bound2.py`, `price2.cpp`, `extend.py` | same search for wider strips, starting from the narrower solution |
| `certify.py`, `certify2.py` | rounding to whole numbers |

| K | G | covered share >= |
|---|---|---|
| 3 | 1 | 6/11 = 0.5454 (the search gives back Goddard's bound) |
| 4 | 3 | 0.5581 |
| 5 | 3 | 0.5625 |
| 6 | 2 | 0.5699 |
| 7 | 2 | 0.5733 |

`../src/helixf.cpp` looks from the other side: packings that repeat under a shift (w, -1). In floating point the
smallest share is 0.6000 for w = 5 to 8, and for w = 9 it lies in [0.592589, 0.594284]. The packing found there
is checked exactly by `check_pattern.py`. No claim is made that 35/59 is the best possible.
