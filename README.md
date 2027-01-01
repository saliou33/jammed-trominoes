# jam: how few trominoes block a board?

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25665928.svg)](https://doi.org/10.5281/zenodo.25665928)

Put 1 × 3 pieces (straight trominoes) or L-shaped ones on a board, without overlap, until no further piece fits.
How few pieces can that take? For straight pieces this is problem 6 of the **USA Mathematical Olympiad 2002**
(tearing blocks of three stamps out of a sheet): it asks to show that the answer b(n) for an n × n board lies between
n²/7 and n²/5, up to a linear term. The exact values were known only up to n = 12.

![A repeating packing below 3/5](figures/plane.png)

## Results (version 1.2, January 2027)

1. **Goddard's conjecture of 1995 is false for 1 × 3 pieces.** W. Goddard conjectured that on the endless board
   a jammed packing by 1 × 3 pieces always covers at least 3/5 of the cells. The packing above is jammed, repeats, and
   covers **24/41 = 0.5854** (version 1.0 had 35/59 = 0.5932). Checked by two short programs and proved in Lean 4
   (`lean/Counter2.lean`). No packing that repeats under a short shift does better (`density/README.md` says which shifts).
2. **A better lower bound.** Every jammed packing covers at least 4623/8000 = 0.5779 of the plane (Goddard could prove
   6/11 = 0.5454). A certificate with whole numbers is checked by a 50-line Python script. A weaker version is fully proved
   in Lean 4 for every finite board: b(n) >= (167 n² - 11000 n)/900, that is 0.1856 n² (`lean/Main.lean`).
   So the true smallest share is between 0.5779 and 0.5854; both ends of the olympiad's bounds can be improved.
3. **New exact values** (bold; the others were in the OEIS):

| n | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|---|---|
| straight, A226918 | **33** | **39** | **44** | **51** | **56** | **64** | |
| L, A238381 | 30 | 35 | 40 | **46** | **51** | **58** | **64** |

   Every bold value has a layout that jams the board and two separate proofs that one piece fewer is impossible.
   Also: L-pieces jam 20 × 20 with 72 and 21 × 21 with 79 (upper bounds only; the proof ran out of memory).

![Jammed 17 × 17 and 18 × 18 boards](figures/boards.png)

## How each result was checked

| Claim | First method | Second, independent method |
|---|---|---|
| layouts exist (upper bounds) | `src/ijam`, `src/vjam` (beam search) | `check.py` reads the picture in `results/` and tests every slot |
| no smaller layout (new terms) | C++ cell-by-cell search (`src/engine.h`) | Rust row-by-row search written separately (`verify/`) |
| published terms | `test.sh` recomputes a(3) to a(12) and a(3) to a(15) with both the value and "one less is impossible" | same with `verify`, without any pruning for n <= 9 |
| 24/41 < 3/5 | `density/check_pattern.py`, `density/check_shift.py` | Lean 4, `lean/Counter2.lean` |
| no short shift below 24/41 | `src/reach.cpp`, floating point | `src/exact.cpp`, whole numbers, same move rules |
| share >= 0.5779 | exact minimum in `density/certify*.py` | `density/check_cert.py`, whole numbers, no shared code |
| b(n) >= (167 n² - 11000 n)/900 | Lean 4, `lean/Main.lean` | axioms used: propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide` |

The two exact searches use the same kind of lower bound (strips, below), written twice in different ways. They are
computer proofs without a machine-checkable certificate.

## How it works

**Exact values.** Fill the board cell by cell and remember only the frontier: per column, how many empty cells end
there or how many cells below are already taken. Two partial boards with the same frontier are interchangeable, so
keep the cheaper one. Three ideas make n = 18 possible:
- *Strips.* Cut the rest of the board into vertical strips. In each strip, count the cells that new pieces must still
  cover, letting pieces stick out over the cuts. These counts are tabulated exactly beforehand. If pieces used so far plus
  a third of the cells needed exceed the target, the partial board is dropped. This removes nearly everything.
- *Half boards.* Turn the board upside down if needed so that the top half holds no more pieces than the bottom half.
  That gives a much tighter test in the top half.
- *Mirror.* A row state and its mirror image are the same state.

**The plane.** See `density/README.md`. The sparsest packing that repeats under one shift is a shortest-mean-cycle
problem on a graph of states. Trying every sideways shift, and not only one row, led from 35/59 to 24/41. 24/41 is not claimed to be the best possible.

## Run it again

    make && ./test.sh                          # C++ solvers, all published terms (a few minutes)
    cd verify && cargo build --release         # Rust verifier
    src/bin/ijam prove 13 13 32 24 work/x      # "NONE": 32 pieces cannot jam 13 x 13  (run through ./run.sh to cap memory)
    verify/target/release/verify I 13 13 32 7 half
    # hardest check, under 2 GB: T=8 MIRROR=1 SLICE=12000000 verify/target/release/verify I 16 16 50 8 half
    # 63 pieces cannot jam 18 x 18: about 3 hours for the first, 5.5 hours for the second. Our logs are in logs/
    #   AT=9 T=8 ./run.sh src/bin/ijam prove 18 18 63 24 work/i18_63     # can be stopped and resumed
    #   T=14 MIRROR=1 SLICE=5000000 verify/target/release/verify I 18 18 63 9 half
    python3 check.py results/straight/*.txt results/L/*.txt
    python3 density/check_pattern.py 57 "$(cat counterexample/w57_L82.txt)"    # 24/41
    python3 density/check_shift.py 7 3 "$(cat counterexample/w7_p3_L82.txt)"   # the same packing, other numbering
    python3 density/check_cert.py density/cert_8_2.json.gz  # share >= 369/640 = 0.5766, 1 minute
    python3 density/check_cert.py density/cert_9_2.json.gz  # share >= 4623/8000 = 0.5779, 6 minutes
    lean/build.sh                              # Lean 4.38.0-rc1, no Mathlib, about 2 minutes

## Prior work, checked live on 22 December 2026, the plane again on 1 January 2027

- OEIS [A226918](https://oeis.org/A226918) (straight): 12 terms, a(12) by Rob Pratt 2019, revision 20 of 22 Aug 2026
  (link repair only). OEIS [A238381](https://oeis.org/A238381) (L): 15 terms, a(13) to a(15) by Rob Pratt 2019,
  revision 19 of 22 Aug 2026. No pending edits shown in either history.
- W. Goddard, [Mistilings with dominoes](https://people.computing.clemson.edu/~goddard/papers/dominoMistiling.pdf),
  Discrete Math. 137 (1995) 361-365: Theorem 2 (L-pieces, share exactly 6/11), section 4 (1 × 3: at least 6/11), Conjecture 1.
- OpenAlex lists five citing papers of Goddard's note and of Walzer, Axenovich, Ueckerdt, *Packing polyominoes clumsily*
  (2014). The latest, E. Miller, *Clumsy Packing of Polyominoes in Finite Space*
  ([arXiv 2203.06675](https://arxiv.org/abs/2203.06675), PUMP J. 7, 2024), treats boards of side equal to the piece size.
  A search excerpt of the 2024 journal version says of the conjecture "Even for m = 3 the result is unknown"; the journal
  version itself was not accessible to us.
- S. Walzer's bachelor thesis *Clumsy packings in the grid* (KIT, 2012) could not be found online, so we have not read
  it. The paper by Walzer, Axenovich and Ueckerdt that builds on it
  ([preprint](https://iag.math.kit.edu/downloads/discrete-math/MA-papers/a-walzer-ueckerdt-clumsy-domino.pdf)) only points
  to Goddard for special pieces. **We know of no earlier counterexample. If you do, please open an issue and we will
  correct this page.**
- E. Pavlov, [jamming L and T pieces](https://doi.org/10.5281/zenodo.25731223) (December 2026): L and T pieces on square boards, no result on straight
  pieces or on the plane.
- Erich Friedman, [Math Magic June 2000](https://erich-friedman.github.io/mathmagic/0600.html): L-pieces in rectangles.
- [USAMO 2002](https://artofproblemsolving.com/wiki/index.php/2002_USAMO_Problems/Problem_6), problem 6. arXiv (titles with "clumsy", abstracts with "tromino") and GitHub code
  search for both A-numbers: nothing with further terms.

## How this was made

Serigne Saliou Lo directed the work and is responsible for the results. The searches, programs, proofs and text were made
with AI assistance (Claude, Anthropic). Each claim was checked as in the table above. This release has not been peer-reviewed.

## Licence and citation

Apache 2.0. To cite: Serigne Saliou Lo, *Jammed packings by trominoes*, Zenodo, 2026,
DOI [10.5281/zenodo.25665928](https://doi.org/10.5281/zenodo.25665928) (all versions). See also `CITATION.cff`.
