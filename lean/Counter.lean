/-!
# Goddard's conjecture (1995) fails for 1 × 3 pieces

Conjecture 1 of W. Goddard, *Mistilings with dominoes*: a jammed packing of the plane by `1 × m` pieces (`m ≥ 3`)
covers at least the share `2m/(m²+1)` of the cells, so 3/5 for `m = 3`. The packing below is jammed, repeats with
period 177 along every row, and covers exactly 105 cells of each period: `105/177 = 35/59 < 3/5`.
Cell `(r, c)` carries letter number `(c + 9 r) mod 177` of `word`. H = first cell of a horizontal piece,
V = top cell of a vertical piece, o = other covered cell, . = empty.
-/
namespace Counter

def word : List Char := "o.o..o.Vo.HooVoVoo.V..o.oo.Vo..o.o..ooVHoo..Vo.o..Hooo..o..V..o.HooVo..Hoo..ooHoo.V..o..V..oHoo..o.Vo..HoooVo..V.V..oo.Vo.o..o.VooVoHoo.oo.o..V.Vo..o..o.o..HooVoVoHoo..o.o..V..V".toList
def at' (i : Nat) : Char := word.getD i '?'

/-- letter of the plane's cell `(r, c)` -/
def res (r c : Int) : Nat := ((c + 9 * r) % 177).toNat
def H (r c : Int) : Bool := at' (res r c) == 'H'
def V (r c : Int) : Bool := at' (res r c) == 'V'

/-- number of pieces covering the cell `(r, c)` -/
def cover (r c : Int) : Nat :=
  (H r c).toNat + (H r (c - 1)).toNat + (H r (c - 2)).toNat + (V r c).toNat + (V (r - 1) c).toNat + (V (r - 2) c).toNat

/-- the same number, computed from the residue of the cell -/
def cov (i : Nat) : Nat :=
  let h k := (at' ((i + 177 - k) % 177) == 'H').toNat
  let v k := (at' ((i + 177 - k) % 177) == 'V').toNat
  h 0 + h 1 + h 2 + v 0 + v 9 + v 18

theorem res_lt (r c : Int) : res r c < 177 := by unfold res; omega
theorem cover_eq (r c : Int) : cover r c = cov (res r c) := by
  have e0 : (res r c + 177 - 0) % 177 = res r c := by unfold res; omega
  have e1 : (res r c + 177 - 1) % 177 = res r (c - 1) := by unfold res; omega
  have e2 : (res r c + 177 - 2) % 177 = res r (c - 2) := by unfold res; omega
  have e3 : (res r c + 177 - 9) % 177 = res (r - 1) c := by unfold res; omega
  have e4 : (res r c + 177 - 18) % 177 = res (r - 2) c := by unfold res; omega
  simp only [cov, cover, H, V, e0, e1, e2, e3, e4]

theorem fin : ∀ i < 177, cov i ≤ 1 ∧ (cov i ≠ 0 ∨ cov ((i + 1) % 177) ≠ 0 ∨ cov ((i + 2) % 177) ≠ 0) ∧
    (cov i ≠ 0 ∨ cov ((i + 9) % 177) ≠ 0 ∨ cov ((i + 18) % 177) ≠ 0) := by decide +kernel

/-- pieces do not overlap -/
theorem disjoint (r c : Int) : cover r c ≤ 1 := by rw [cover_eq]; exact (fin _ (res_lt r c)).1

/-- no further horizontal piece fits -/
theorem no_room_h (r c : Int) : cover r c ≠ 0 ∨ cover r (c + 1) ≠ 0 ∨ cover r (c + 2) ≠ 0 := by
  have h := (fin _ (res_lt r c)).2.1
  have e1 : (res r c + 1) % 177 = res r (c + 1) := by unfold res; omega
  have e2 : (res r c + 2) % 177 = res r (c + 2) := by unfold res; omega
  rwa [e1, e2, ← cover_eq, ← cover_eq, ← cover_eq] at h

/-- no further vertical piece fits -/
theorem no_room_v (r c : Int) : cover r c ≠ 0 ∨ cover (r + 1) c ≠ 0 ∨ cover (r + 2) c ≠ 0 := by
  have h := (fin _ (res_lt r c)).2.2
  have e1 : (res r c + 9) % 177 = res (r + 1) c := by unfold res; omega
  have e2 : (res r c + 18) % 177 = res (r + 2) c := by unfold res; omega
  rwa [e1, e2, ← cover_eq, ← cover_eq, ← cover_eq] at h

/-- every row repeats after 177 cells ... -/
theorem periodic (r c : Int) : cover r (c + 177) = cover r c := by
  have : res r (c + 177) = res r c := by unfold res; omega
  rw [cover_eq, cover_eq, this]

/-- ... and the residues of 177 consecutive cells of a row are all different, so each period has 105 covered cells -/
theorem residues (r c c' : Int) (h : 0 ≤ c' - c) (h' : c' - c < 177) (e : res r c = res r c') : c = c' := by
  unfold res at e; omega
theorem count : ((List.range 177).map cov).sum = 105 := by decide +kernel
theorem below : (105 : Int) * 5 < 3 * 177 := by decide

end Counter
#print axioms Counter.disjoint
#print axioms Counter.no_room_h
#print axioms Counter.no_room_v
#print axioms Counter.count
