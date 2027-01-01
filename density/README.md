# How empty can a jammed plane be? (straight trominoes)

**Question.** Put straight trominoes on an endless board until no more fit. What is the smallest possible share of
covered cells? Goddard asked this in 1995, conjectured 3/5 and could prove at least 6/11 = 0.5454... The conjecture is
false: `../counterexample/w7_p3_L82.txt` covers 24/41 = 0.58537 (version 1.0 had 35/59 = 0.5932). This folder gives a better lower bound.
The true value lies between the two and is not known.

**Result.** The covered share is at least **4623/8000 = 0.577875** (`cert_9_2.json.gz`), so at least 0.192625 pieces
per cell. In the words of USAMO 2002, problem 6: b(n) >= 0.192625 n^2 - O(n), where the olympiad asked for 1/7.

Check it (standard Python, whole numbers only):

    python3 check_cert.py cert_9_2.json.gz      # 0.577875, 6 minutes, 145,575,008 transitions
    python3 check_cert.py cert_8_2.json.gz      # 0.576562, 1 minute, 19,710,188 transitions
    python3 check_cert.py cert_6_2.json.gz      # 0.569925, seconds

## Why the certificate proves the bound

1. Name every cell of a jammed packing: `e` empty with a covered cell above, `f` empty with an empty cell above,
   `T U W` top, middle, bottom of a vertical piece, `x y z` first, second, third cell of a horizontal piece. Three empty cells are never
   stacked, so the number of `f` is exactly the number of pairs of empty cells one above the other.
2. Look at the packing through a strip K columns wide. A situation s says, for each column, how many empty cells
   end just above the row (0, 1, 2) or whether the next one or two cells are already covered. Filling the next row
   with a word w leads from s to t, and t depends on w only. `check_cert.py` lists every word allowed by the rules inside the strip. Horizontal pieces
   may stick out on the left and right, so every real packing gives allowed words (and some impossible ones, which can only
   weaken the bound).
3. The certificate gives whole numbers pi (one per situation), phi, a, b and a scale S > 0. With M = K(K-1)S, every transition must satisfy
   cost(w) + pi[t] - pi[s] >= B, where

       cost(w) = S(K-1) * (covered cells of w) - a(K-1) * (#T - #x) - b * ((K-1) * #f - K * (pairs of empty neighbours in w))
                 + sum over p = 1..K-G of (phi_p[letters at places 0..G-1] - phi_p[letters at places p..p+G-1])

4. Add this up over all rows and all horizontal places of the strip inside an n x n window.
   - The pi terms telescope down each strip: only the two ends remain.
   - The phi terms compare how often a pattern of G letters occurs at place p and at place 0 of the strip. Over all
     places these are the same occurrences, except near the border.
   - Away from the border a cell lies in K strips and a pair of neighbours in a row in K-1 of them. This is why the b term carries K-1 and K: it becomes
     (pairs of empty cells one above the other) - (pairs side by side). The a term becomes (vertical pieces) - (horizontal pieces).
   - Now turn the packing by a quarter turn and read its letters afresh. The turned packing is jammed too, the same certificate applies, and both differences
     change sign (up to which cell of a piece or pair is counted, which matters only at the border). Adding the two copies removes a and b.
   What is left is M * (covered cells) >= B * n^2 - C * n, with the same C for every jammed packing and every window. Hence the covered share
   of large windows, wherever they lie, is at least B / M in the limit; no density has to exist.

## Files

| File | What |
|---|---|
| `check_cert.py` | the checker; shares no code with the search |
| `cert_*.json.gz` | certificates: strip width K, pattern length G |
| `bound.py`, `price.cpp` | search: linear programme over cycles, pricing by value iteration (K <= 6) |
| `bound2.py`, `price2.cpp`, `extend.py` | same search for wider strips, starting from the narrower solution |
| `certify.py`, `certify2.py` | rounding to whole numbers |
| `check_shift.py` | checks a repeating pattern (W, P, word) from the definition |

| K | G | covered share >= |
|---|---|---|
| 3 | 1 | 6/11 = 0.5454 (the search gives back Goddard's bound) |
| 4 | 3 | 0.5581 |
| 5 | 3 | 0.5625 |
| 6 | 2 | 0.5699 |
| 7 | 2 | 0.573321 |
| 8 | 2 | 0.576562 |
| 9 | 2 | 0.577875 |

## From the other side: sparse packings

`../src/reach.cpp` finds the sparsest jammed packing among those that repeat under one shift, W columns right and P rows up
(0 < P < W, no common factor). Version 1.0 had only tried P = 1. With W = 7, P = 3 it gives **24/41 = 0.58537**, 48 covered cells of 82.

- `../src/exact.cpp` proves in whole numbers that **no jammed packing with such a shift covers less than 24/41, for every W from 2 to 10 and for
  W = 11 with P = 1 to 6**. It shares the move rules with `reach.cpp`; those were compared with direct listings of all packings for small W.
- Not covered: W = 11 with P = 7 to 10 (too much memory for us), shifts with a common factor, longer shifts, packings that do not repeat.
  **We do not claim that 24/41 is the smallest possible share.**
- Length 4: among the shifts tried (W = 5 to 9, floating point) nothing is below Goddard's 8/17. His conjecture stays open there.
