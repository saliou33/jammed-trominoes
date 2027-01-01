# Changes

## 1.2.0 (not released yet)

- A sparser jammed packing of the plane by straight pieces: 24/41 = 0.58537 of the cells (1.0.0 had 35/59 = 0.59322). Proved in Lean 4 (`lean/Counter2.lean`).
- No packing that repeats under one short shift (W columns right, P rows up, without common factor) covers less: W = 2 to 10, and W = 11 with P = 1 to 6.
  Whole-number computation, `src/exact.cpp`. We do not claim that 24/41 is the smallest possible share.
- Better lower bound: every jammed packing covers at least 4623/8000 = 0.577875 (1.0.0 had 16053/28000 = 0.573321).
- `density/check_cert.py` now refuses files with entries that are not whole numbers or with a negative scale. The earlier version could be fooled by such
  forged files; the published certificates were never affected and pass the new version.
- The argument for the lower bound is written out in full in `density/README.md`.

## 1.1.0 (December 2026)

- New exact value: 64 straight pieces are needed on the 18 × 18 board (OEIS A226918, n = 18). Version 1.0.0 said 63 or 64.
  Two searches written separately, one in C++ and one in Rust, find no jammed layout with 63 pieces or fewer. Their logs are in `logs/`.
- Nothing else changes: the other values, the 35/59 packing and the lower bound are those of 1.0.0.

## 1.0.0 (26 December 2026)

- First archived release.
