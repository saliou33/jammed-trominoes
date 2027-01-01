/-!
# A jammed packing of 1 × 3 pieces that covers 24/41 of the plane (numbering c + 57 r, rows downwards)

Conjecture 1 of W. Goddard, *Mistilings with dominoes*: a jammed packing of the plane by `1 × m` pieces (`m ≥ 3`)
covers at least the share `2m/(m²+1)` of the cells, so 3/5 for `m = 3`. The packing below is jammed, repeats with
period 82 along every row, and covers exactly 48 cells of each period: `48/82 = 24/41 < 3/5`.
Cell `(r, c)` carries letter number `(c + 57 r) mod 82` of `word`. H = first cell of a horizontal piece,
V = top cell of a vertical piece, o = other covered cell, . = empty.
-/
namespace Counter2

def word : List Char := "o..V.V..V..o.oo.o..VHoo..oHooo..HoooVooVoVHoo..HooVo..oHoo..o.oV.o..o..o.o..o..V..".toList
def at' (i : Nat) : Char := word.getD i '?'

/-- letter of the plane's cell `(r, c)` -/
def res (r c : Int) : Nat := ((c + 57 * r) % 82).toNat
def H (r c : Int) : Bool := at' (res r c) == 'H'
def V (r c : Int) : Bool := at' (res r c) == 'V'

/-- number of pieces covering the cell `(r, c)` -/
def cover (r c : Int) : Nat :=
  (H r c).toNat + (H r (c - 1)).toNat + (H r (c - 2)).toNat + (V r c).toNat + (V (r - 1) c).toNat + (V (r - 2) c).toNat

/-- the same number, computed from the residue of the cell -/
def cov (i : Nat) : Nat :=
  let h k := (at' ((i + 82 - k) % 82) == 'H').toNat
  let v k := (at' ((i + 82 - k) % 82) == 'V').toNat
  h 0 + h 1 + h 2 + v 0 + v 57 + v 32

theorem res_lt (r c : Int) : res r c < 82 := by unfold res; omega
theorem cover_eq (r c : Int) : cover r c = cov (res r c) := by
  have e0 : (res r c + 82 - 0) % 82 = res r c := by unfold res; omega
  have e1 : (res r c + 82 - 1) % 82 = res r (c - 1) := by unfold res; omega
  have e2 : (res r c + 82 - 2) % 82 = res r (c - 2) := by unfold res; omega
  have e3 : (res r c + 82 - 57) % 82 = res (r - 1) c := by unfold res; omega
  have e4 : (res r c + 82 - 32) % 82 = res (r - 2) c := by unfold res; omega
  simp only [cov, cover, H, V, e0, e1, e2, e3, e4]

theorem fin : ∀ i < 82, cov i ≤ 1 ∧ (cov i ≠ 0 ∨ cov ((i + 1) % 82) ≠ 0 ∨ cov ((i + 2) % 82) ≠ 0) ∧
    (cov i ≠ 0 ∨ cov ((i + 57) % 82) ≠ 0 ∨ cov ((i + 32) % 82) ≠ 0) := by decide +kernel

/-- pieces do not overlap -/
theorem disjoint (r c : Int) : cover r c ≤ 1 := by rw [cover_eq]; exact (fin _ (res_lt r c)).1

/-- no further horizontal piece fits -/
theorem no_room_h (r c : Int) : cover r c ≠ 0 ∨ cover r (c + 1) ≠ 0 ∨ cover r (c + 2) ≠ 0 := by
  have h := (fin _ (res_lt r c)).2.1
  have e1 : (res r c + 1) % 82 = res r (c + 1) := by unfold res; omega
  have e2 : (res r c + 2) % 82 = res r (c + 2) := by unfold res; omega
  rwa [e1, e2, ← cover_eq, ← cover_eq, ← cover_eq] at h

/-- no further vertical piece fits -/
theorem no_room_v (r c : Int) : cover r c ≠ 0 ∨ cover (r + 1) c ≠ 0 ∨ cover (r + 2) c ≠ 0 := by
  have h := (fin _ (res_lt r c)).2.2
  have e1 : (res r c + 57) % 82 = res (r + 1) c := by unfold res; omega
  have e2 : (res r c + 32) % 82 = res (r + 2) c := by unfold res; omega
  rwa [e1, e2, ← cover_eq, ← cover_eq, ← cover_eq] at h

/-- every row repeats after 82 cells ... -/
theorem periodic (r c : Int) : cover r (c + 82) = cover r c := by
  have : res r (c + 82) = res r c := by unfold res; omega
  rw [cover_eq, cover_eq, this]

/-- ... and the residues of 82 consecutive cells of a row are all different, so each period has 48 covered cells -/
theorem residues (r c c' : Int) (h : 0 ≤ c' - c) (h' : c' - c < 82) (e : res r c = res r c') : c = c' := by
  unfold res at e; omega
theorem count : ((List.range 82).map cov).sum = 48 := by decide +kernel
theorem below : (48 : Int) * 5 < 3 * 82 := by decide

/-- covered cells among the `n` cells of row `r` that start at column `c` -/
def rowSum (r c : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => rowSum r c n + cover r (c + n)
/-- the same along the residues, starting at residue `i` -/
def resSum (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => resSum i n + cov ((i + n) % 82)
theorem rowSum_eq (r c : Int) (n : Nat) : rowSum r c n = resSum (res r c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (res r c + n) % 82 = res r (c + n) := by unfold res; omega
    simp only [rowSum, resSum, ih, cover_eq, e]
theorem allStarts : ∀ i < 82, resSum i 82 = 48 := by decide +kernel
/-- any 82 neighbouring cells of any row hold exactly 48 covered cells: the share is 48/82 = 24/41 -/
theorem share (r c : Int) : rowSum r c 82 = 48 := by rw [rowSum_eq]; exact allStarts _ (res_lt r c)

end Counter2
#print axioms Counter2.disjoint
#print axioms Counter2.no_room_h
#print axioms Counter2.no_room_v
#print axioms Counter2.count
#print axioms Counter2.share
