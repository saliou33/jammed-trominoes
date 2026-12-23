import Check
/-!
# A jammed board is never too empty

Straight trominoes are laid on an `n × n` board until no more fit. `Jam.main`: the number of pieces is at least
`(167 n² - C n) / 900`, i.e. about `0.1856 n²`. (USAMO 2002/6 asks for `n²/7`; Goddard 1995 gives `(2/11) n² ≈ 0.1818 n²`.)
Core Lean only, no Mathlib.
-/
namespace Jam

/-! ## Finite sums -/

def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_add (n : Nat) (f g : Nat → Int) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_mul (n : Nat) (k : Int) (f : Nat → Int) : sum n (fun i => k * f i) = k * sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Int.mul_add]

theorem sum_const (n : Nat) (k : Int) : sum n (fun _ => k) = n * k := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Int.natCast_add, Int.add_mul]; omega

theorem sum_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => simp only [sum]; have := ih (fun i hi => h i (by omega)); have := h n (by omega); omega

theorem sum_comm (n m : Nat) (f : Nat → Nat → Int) :
    sum n (fun i => sum m (fun j => f i j)) = sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => simp [sum, sum_const]
  | succ n ih => simp only [sum, ih, sum_add]

theorem sum_tele (n : Nat) (p : Nat → Int) : sum n (fun i => p (i + 1) - p i) = p n - p 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih]; omega

/-- Moving a window by at most 3 cells changes a bounded sum by at most `3F`. -/
theorem sum_shift (f : Nat → Int) (F : Int) (hF : ∀ i, -F ≤ f i ∧ f i ≤ F) (m : Nat) :
    ∀ p, p ≤ 3 → sum (m + 3) f - 3 * F ≤ sum m (fun i => f (i + p)) ∧
      sum m (fun i => f (i + p)) ≤ sum (m + 3) f + 3 * F := by
  have step : ∀ (g : Nat → Int) (m : Nat), sum m (fun i => g (i + 1)) = sum (m + 1) g - g 0 := by
    intro g m; induction m with
    | zero => simp [sum]
    | succ m ih => simp only [sum] at *; omega
  have h0 := hF 0; have h1 := hF 1; have h2 := hF 2
  have a0 := hF m; have a1 := hF (m + 1); have a2 := hF (m + 2)
  have e1 := step f m
  have e2 := step (fun i => f (i + 1)) m
  have e3 := step (fun i => f (i + 2)) m
  have e21 := step f (m + 1)
  have e31 := step (fun i => f (i + 1)) (m + 1)
  have e32 := step f (m + 2)
  simp only [sum, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at *
  intro p hp
  match p, hp with
  | 0, _ => have e0 : sum m (fun i => f (i + 0)) = sum m f := rfl
            rw [e0]; omega
  | 1, _ => omega
  | 2, _ => omega
  | 3, _ => omega

/-! ## Layouts -/

/-- `H r c` (`V r c`): a horizontal (vertical) piece has its first cell at row `r`, column `c`. -/
structure Layout where
  H : Nat → Nat → Bool
  V : Nat → Nat → Bool

namespace Layout
variable (L : Layout)

/-- second / third cell of a horizontal piece, middle / bottom cell of a vertical piece at `(r, c)` -/
def H2 : Nat → Nat → Bool | r, c + 1 => L.H r c | _, 0 => false
def H3 : Nat → Nat → Bool | r, c + 2 => L.H r c | _, _ => false
def V2 : Nat → Nat → Bool | r + 1, c => L.V r c | 0, _ => false
def V3 : Nat → Nat → Bool | r + 2, c => L.V r c | _, _ => false

/-- number of pieces covering the cell -/
def cover (r c : Nat) : Nat :=
  (L.H r c).toNat + (L.H2 r c).toNat + (L.H3 r c).toNat + (L.V r c).toNat + (L.V2 r c).toNat + (L.V3 r c).toNat

/-- A jammed layout: pieces inside the `n × n` board, no overlap, and no straight run of three empty cells. -/
structure Jammed (n : Nat) : Prop where
  hIn : ∀ r c, L.H r c = true → r < n ∧ c + 2 < n
  vIn : ∀ r c, L.V r c = true → r + 2 < n ∧ c < n
  disj : ∀ r c, L.cover r c ≤ 1
  noH : ∀ r c, r < n → c + 2 < n → ¬(L.cover r c = 0 ∧ L.cover r (c + 1) = 0 ∧ L.cover r (c + 2) = 0)
  noV : ∀ r c, r + 2 < n → c < n → ¬(L.cover r c = 0 ∧ L.cover (r + 1) c = 0 ∧ L.cover (r + 2) c = 0)

def b2i (b : Bool) : Int := b.toNat

/-- number of pieces -/
def pieces (n : Nat) : Int := sum n fun r => sum n fun c => b2i (L.H r c) + b2i (L.V r c)

/-! ## Labels -/

def upEmpty : Nat → Nat → Bool | r + 1, c => L.cover r c == 0 | 0, _ => false

/-- 0/1 empty (cell above covered / empty), 2,3,4 vertical piece, 5,6,7 horizontal piece -/
def lab (r c : Nat) : Nat :=
  if L.H r c then 5 else if L.H2 r c then 6 else if L.H3 r c then 7 else
  if L.V r c then 2 else if L.V2 r c then 3 else if L.V3 r c then 4 else if L.upEmpty r c then 1 else 0
end Layout

/-- situation of column `c` just before row `r` -/
def Layout.dg (L : Layout) : Nat → Nat → Nat | 0, _ => 0 | r + 1, c => dn (L.lab r c)

theorem dg_lt (L : Layout) (r c : Nat) : L.dg r c < 5 := by cases r <;> simp [Layout.dg, dn_lt]
theorem lab_lt (L : Layout) (r c : Nat) : L.lab r c < 8 := by
  unfold Layout.lab; repeat' split
  all_goals omega

section
variable {L : Layout} {n : Nat} (J : L.Jammed n)
include J

theorem okCol_lab {r c : Nat} (hr : r < n) (hc : c < n) : okCol (L.dg r c) (L.lab r c) = true := by
  cases r with
  | zero => exact col0B (L.H 0 c) (L.H2 0 c) (L.H3 0 c) (L.V 0 c)
  | succ r =>
    have h3 : L.V3 (r+1) c = L.V2 r c := by cases r <;> rfl
    show okCol (dn (L.lab r c)) (labB (L.H (r+1) c) (L.H2 (r+1) c) (L.H3 (r+1) c) (L.V (r+1) c) (L.V2 (r+1) c)
      (L.V3 (r+1) c) (L.upEmpty (r+1) c)) = true
    rw [h3]
    refine colB (L.H r c) (L.H2 r c) (L.H3 r c) (L.V r c) (L.V2 r c) (L.V3 r c) (L.upEmpty r c)
      (L.H (r+1) c) (L.H2 (r+1) c) (L.H3 (r+1) c) (L.V (r+1) c) (J.disj r c) ?_ ?_
    · have := J.disj (r+1) c; rw [Layout.cover, h3] at this; exact this
    · intro hu h0 h1
      have h1 : L.cover (r+1) c = 0 := by rw [Layout.cover, h3]; exact h1
      cases r with
      | zero => exact absurd hu (by simp [Layout.upEmpty])
      | succ r => exact J.noV r c hr hc ⟨by simpa [Layout.upEmpty] using hu, h0, h1⟩

theorem okPair_lab (r c : Nat) : okPair (L.lab r c) (L.lab r (c+1)) = true := by
  have h3 : L.H3 r (c+1) = L.H2 r c := by cases c <;> rfl
  show okPair (L.lab r c) (labB (L.H r (c+1)) (L.H2 r (c+1)) (L.H3 r (c+1)) (L.V r (c+1)) (L.V2 r (c+1))
    (L.V3 r (c+1)) (L.upEmpty r (c+1))) = true
  have d := J.disj r (c+1)
  rw [Layout.cover, h3] at d
  rw [h3]
  exact pairB (L.H r c) (L.H2 r c) (L.H3 r c) (L.V r c) (L.V2 r c) (L.V3 r c) (L.upEmpty r c)
    (L.H r (c+1)) (L.V r (c+1)) (L.V2 r (c+1)) (L.V3 r (c+1)) (L.upEmpty r (c+1)) (J.disj r c) d

theorem okTri_lab {r c : Nat} (hr : r < n) (hc : c + 2 < n) : okTri (L.lab r c) (L.lab r (c+1)) (L.lab r (c+2)) = true := by
  have e : ∀ c, L.lab r c < 2 ↔ L.cover r c = 0 := fun c => emptyB _ _ _ _ _ _ _
  have := J.noH r c hr hc
  by_cases h0 : L.cover r c = 0 <;> by_cases h1 : L.cover r (c+1) = 0 <;> by_cases h2 : L.cover r (c+2) = 0 <;>
    simp_all [okTri]
end

/-! ## Adding up -/

section
variable {L : Layout} {m : Nat} (J : L.Jammed (m + 3))
include J

def rowCost (L : Layout) (r x : Nat) : Int := cost (L.lab r x) (L.lab r (x+1)) (L.lab r (x+2)) (L.lab r (x+3))
def P (L : Layout) (r x : Nat) : Int := pot (L.dg r x) (L.dg r (x+1)) (L.dg r (x+2)) (L.dg r (x+3))

theorem strip {x : Nat} (hx : x < m) : bnd * (m + 3 : Nat) - 1400 ≤ sum (m+3) fun r => rowCost L r x := by
  have h : ∀ r, r < m + 3 → bnd ≤ rowCost L r x + (P L (r+1) x - P L r x) := by
    intro r hr
    have := cert (dg_lt L r x) (dg_lt L r (x+1)) (dg_lt L r (x+2)) (dg_lt L r (x+3))
      (lab_lt L r x) (lab_lt L r (x+1)) (lab_lt L r (x+2)) (lab_lt L r (x+3))
      (okCol_lab J hr (by omega)) (okCol_lab J hr (by omega)) (okCol_lab J hr (by omega)) (okCol_lab J hr (by omega))
      (okPair_lab J r x) (okPair_lab J r (x+1)) (okPair_lab J r (x+2))
      (okTri_lab J hr (by omega)) (okTri_lab J hr (by omega))
    simp only [rowCost, P, Layout.dg] at *; omega
  have h1 := sum_le h
  rw [sum_const, sum_add, sum_tele (m+3) (fun r => P L r x)] at h1
  have b1 := pot_bd _ (dg_lt L (m+3) x) _ (dg_lt L (m+3) (x+1)) _ (dg_lt L (m+3) (x+2)) _ (dg_lt L (m+3) (x+3))
  have b0 := pot_bd _ (dg_lt L 0 x) _ (dg_lt L 0 (x+1)) _ (dg_lt L 0 (x+2)) _ (dg_lt L 0 (x+3))
  simp only [P] at h1
  rw [Int.mul_comm]; omega
end

/-- pair of side-by-side empty cells ending at column `c` (0 in the first column) -/
def eeAt (L : Layout) (r : Nat) : Nat → Int | 0 => 0 | c + 1 => ee (L.lab r c) (L.lab r (c+1))

theorem row_le (L : Layout) (r m : Nat) :
    sum m (fun x => rowCost L r x) ≤ 600 * sum (m+3) (fun c => cv (L.lab r c)) - 12 * cA * sum (m+3) (fun c => hv (L.lab r c))
      - 12 * cB * (sum (m+3) (fun c => on (L.lab r c)) - sum (m+3) (fun c => eeAt L r c)) + 5000 := by
  have bc : ∀ i, -1 ≤ cv (L.lab r i) ∧ cv (L.lab r i) ≤ 1 := fun i => by unfold cv; split <;> omega
  have bh : ∀ i, -1 ≤ hv (L.lab r i) ∧ hv (L.lab r i) ≤ 1 := fun i => by unfold hv; repeat' split <;> omega
  have bo : ∀ i, -1 ≤ on (L.lab r i) ∧ on (L.lab r i) ≤ 1 := fun i => by unfold on; split <;> omega
  have be : ∀ i, -1 ≤ eeAt L r i ∧ eeAt L r i ≤ 1 := fun i => by
    cases i with
    | zero => simp [eeAt]
    | succ i => simp only [eeAt, ee]; split <;> omega
  have b1 : ∀ i, -160 ≤ ph1 (L.lab r i) (L.lab r (i+1)) ∧ ph1 (L.lab r i) (L.lab r (i+1)) ≤ 160 :=
    fun i => ph1_bd _ (lab_lt ..) _ (lab_lt ..)
  have b2 : ∀ i, -160 ≤ ph2 (L.lab r i) (L.lab r (i+1)) ∧ ph2 (L.lab r i) (L.lab r (i+1)) ≤ 160 :=
    fun i => ph2_bd _ (lab_lt ..) _ (lab_lt ..)
  have sc := sum_shift _ 1 bc m
  have sh := sum_shift _ 1 bh m
  have so := sum_shift _ 1 bo m
  have se := sum_shift _ 1 be m
  have s1 := sum_shift _ 160 b1 m
  have s2 := sum_shift _ 160 b2 m
  have key : ∀ x, rowCost L r x =
      150 * (cv (L.lab r (x+0)) + cv (L.lab r (x+1)) + cv (L.lab r (x+2)) + cv (L.lab r (x+3)))
      + (-(3 * cA)) * (hv (L.lab r (x+0)) + hv (L.lab r (x+1)) + hv (L.lab r (x+2)) + hv (L.lab r (x+3)))
      + (-(3 * cB)) * (on (L.lab r (x+0)) + on (L.lab r (x+1)) + on (L.lab r (x+2)) + on (L.lab r (x+3)))
      + (4 * cB) * (eeAt L r (x+1) + eeAt L r (x+2) + eeAt L r (x+3))
      + (ph1 (L.lab r (x+0)) (L.lab r (x+0+1)) + (-1) * ph1 (L.lab r (x+1)) (L.lab r (x+1+1)))
      + (ph2 (L.lab r (x+0)) (L.lab r (x+0+1)) + (-1) * ph2 (L.lab r (x+2)) (L.lab r (x+2+1))) := by
    intro x; simp only [rowCost, cost, eeAt, cA, cB, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]; omega
  have ex : sum (m+3) (fun c => eeAt L r c) = sum (m+3) (eeAt L r) := rfl
  simp only [key, sum_add, sum_mul, cA, cB]
  have := sc 0 (by omega); have := sc 1 (by omega); have := sc 2 (by omega); have := sc 3 (by omega)
  have := sh 0 (by omega); have := sh 1 (by omega); have := sh 2 (by omega); have := sh 3 (by omega)
  have := so 0 (by omega); have := so 1 (by omega); have := so 2 (by omega); have := so 3 (by omega)
  have := se 1 (by omega); have := se 2 (by omega); have := se 3 (by omega)
  have := s1 0 (by omega); have := s1 1 (by omega); have := s2 0 (by omega); have := s2 2 (by omega)
  omega

/-! ## Board totals -/
def tot (n : Nat) (f : Nat → Nat → Int) : Int := sum n fun r => sum n fun c => f r c
theorem tot_comm (n : Nat) (f : Nat → Nat → Int) : tot n f = tot n (fun r c => f c r) := sum_comm n n f
theorem tot_congr {n : Nat} {f g : Nat → Nat → Int} (h : ∀ r c, r < n → c < n → f r c = g r c) : tot n f = tot n g :=
  sum_congr fun r hr => sum_congr fun c hc => h r c hr hc
theorem tot_add (n : Nat) (f g : Nat → Nat → Int) : tot n (fun r c => f r c + g r c) = tot n f + tot n g := by
  simp only [tot, sum_add]

theorem half {L : Layout} {m : Nat} (J : L.Jammed (m + 3)) :
    m * (bnd * (m + 3 : Nat) - 1400) ≤ 600 * tot (m+3) (fun r c => cv (L.lab r c)) - 12 * cA * tot (m+3) (fun r c => hv (L.lab r c))
      - 12 * cB * (tot (m+3) (fun r c => on (L.lab r c)) - tot (m+3) (fun r c => eeAt L r c)) + (m + 3 : Nat) * 5000 := by
  have h := sum_le (n := m) (f := fun _ => bnd * (m + 3 : Nat) - 1400) fun x hx => strip J hx
  rw [sum_const, sum_comm] at h
  refine Int.le_trans h (Int.le_trans (sum_le fun r _ => row_le L r m) ?_)
  have e : ∀ r, 600 * sum (m+3) (fun c => cv (L.lab r c)) - 12 * cA * sum (m+3) (fun c => hv (L.lab r c))
      - 12 * cB * (sum (m+3) (fun c => on (L.lab r c)) - sum (m+3) (fun c => eeAt L r c)) + 5000
      = 600 * sum (m+3) (fun c => cv (L.lab r c)) + (-(12 * cA)) * sum (m+3) (fun c => hv (L.lab r c))
      + (-(12 * cB)) * sum (m+3) (fun c => on (L.lab r c)) + (12 * cB) * sum (m+3) (fun c => eeAt L r c) + 5000 := by
    intro r; simp only [cA, cB]; omega
  rw [sum_congr (fun r _ => e r)]
  simp only [sum_add, sum_mul, sum_const, tot, cA, cB]; omega

/-! ## The four totals -/
theorem sum_shift1 (n : Nat) (f g : Nat → Int) (h0 : g 0 = 0) (hs : ∀ i, g (i+1) = f i) (hl : ∀ i, i + 1 = n → f i = 0) :
    sum n g = sum n f := by
  have : ∀ k, sum (k+1) g = sum k f := by
    intro k; induction k with
    | zero => simp [sum, h0]
    | succ k ih => simp only [sum] at *; rw [ih, hs]
  cases n with
  | zero => rfl
  | succ k => rw [this k]; simp only [sum]; rw [hl k rfl]; omega

section
open Layout
variable {L : Layout} {n : Nat} (J : L.Jammed n)
include J

theorem cov_tot : tot n (fun r c => cv (L.lab r c)) = 3 * L.pieces n := by
  have e : ∀ r c, cv (L.lab r c) = b2i (L.H r c) + b2i (L.H2 r c) + b2i (L.H3 r c) + b2i (L.V r c) + b2i (L.V2 r c) + b2i (L.V3 r c) := by
    intro r c
    have := covB (L.H r c) (L.H2 r c) (L.H3 r c) (L.V r c) (L.V2 r c) (L.V3 r c) (L.upEmpty r c) (J.disj r c)
    have h2 : cv (L.lab r c) = ((if 2 ≤ L.lab r c then 1 else 0 : Nat) : Int) := by unfold cv; split <;> rfl
    rw [h2]; change ((if 2 ≤ labB _ _ _ _ _ _ _ then 1 else 0 : Nat) : Int) = _; rw [this]; simp only [cntB, b2i]; omega
  have zH : ∀ r c, n ≤ c + 2 → b2i (L.H r c) = 0 := fun r c h => by
    cases hh : L.H r c with
    | false => rfl
    | true => have := (J.hIn r c hh).2; omega
  have zV : ∀ r c, n ≤ r + 2 → b2i (L.V r c) = 0 := fun r c h => by
    cases hh : L.V r c with
    | false => rfl
    | true => have := (J.vIn r c hh).1; omega
  have h2 : tot n (fun r c => b2i (L.H2 r c)) = tot n (fun r c => b2i (L.H r c)) :=
    sum_congr fun r _ => sum_shift1 n _ _ rfl (fun _ => rfl) fun i hi => zH r i (by omega)
  have h3 : tot n (fun r c => b2i (L.H3 r c)) = tot n (fun r c => b2i (L.H2 r c)) :=
    sum_congr fun r _ => sum_shift1 n _ _ rfl (fun i => by cases i <;> rfl) fun i hi => by
      cases i with
      | zero => rfl
      | succ i => exact zH r i (by omega)
  have v2 : tot n (fun r c => b2i (L.V2 r c)) = tot n (fun r c => b2i (L.V r c)) := by
    rw [tot_comm, tot_comm n fun r c => b2i (L.V r c)]
    exact sum_congr fun c _ => sum_shift1 n _ _ rfl (fun _ => rfl) fun i hi => zV i c (by omega)
  have v3 : tot n (fun r c => b2i (L.V3 r c)) = tot n (fun r c => b2i (L.V2 r c)) := by
    rw [tot_comm, tot_comm n fun r c => b2i (L.V2 r c)]
    exact sum_congr fun c _ => sum_shift1 n _ _ rfl (fun i => by cases i <;> rfl) fun i hi => by
      cases i with
      | zero => rfl
      | succ i => exact zV i c (by omega)
  have p : L.pieces n = tot n (fun r c => b2i (L.H r c)) + tot n (fun r c => b2i (L.V r c)) := tot_add n _ _
  simp only [e, tot_add]; omega

theorem hv_tot : tot n (fun r c => hv (L.lab r c)) = tot n (fun r c => b2i (L.V r c)) - tot n (fun r c => b2i (L.H r c)) := by
  have e : ∀ r c, hv (L.lab r c) = b2i (L.V r c) + (-1) * b2i (L.H r c) := by
    intro r c
    have a := hB (L.H r c) (L.H2 r c) (L.H3 r c) (L.V r c) (L.V2 r c) (L.V3 r c) (L.upEmpty r c) (J.disj r c)
    have b := vB (L.H r c) (L.H2 r c) (L.H3 r c) (L.V r c) (L.V2 r c) (L.V3 r c) (L.upEmpty r c) (J.disj r c)
    change (L.lab r c = 5 ↔ _) at a; change (L.lab r c = 2 ↔ _) at b
    unfold hv b2i; simp only [a, b]
    cases L.H r c <;> cases L.V r c <;> rfl
  simp only [e, tot_add]; simp only [tot, sum_mul]; omega
end

/-- two empty cells, one above the other, the lower one at `(r, c)` -/
def vv (L : Layout) : Nat → Nat → Int | 0, _ => 0 | r + 1, c => if L.cover r c = 0 ∧ L.cover (r+1) c = 0 then 1 else 0
def hh (L : Layout) : Nat → Nat → Int | _, 0 => 0 | r, c + 1 => if L.cover r c = 0 ∧ L.cover r (c+1) = 0 then 1 else 0

theorem on_vv (L : Layout) (r c : Nat) : on (L.lab r c) = vv L r c := by
  have := oneB (L.H r c) (L.H2 r c) (L.H3 r c) (L.V r c) (L.V2 r c) (L.V3 r c) (L.upEmpty r c)
  change (L.lab r c = 1 ↔ (L.upEmpty r c = true ∧ L.cover r c = 0)) at this
  unfold on; simp only [this]
  cases r <;> simp [vv, Layout.upEmpty]

theorem ee_hh (L : Layout) (r c : Nat) : eeAt L r c = hh L r c := by
  have e : ∀ c, L.lab r c < 2 ↔ L.cover r c = 0 := fun c => emptyB _ _ _ _ _ _ _
  cases c <;> simp [eeAt, hh, ee, e]

/-! ## The board turned over its diagonal -/
def Layout.flip (L : Layout) : Layout := ⟨fun r c => L.V c r, fun r c => L.H c r⟩

theorem flip_cover (L : Layout) (r c : Nat) : L.flip.cover r c = L.cover c r := by
  have a : L.flip.H2 r c = L.V2 c r := by cases c <;> rfl
  have b : L.flip.H3 r c = L.V3 c r := by
    match c with | 0 => rfl | 1 => rfl | _ + 2 => rfl
  have d : L.flip.V2 r c = L.H2 c r := by cases r <;> rfl
  have e : L.flip.V3 r c = L.H3 c r := by
    match r with | 0 => rfl | 1 => rfl | _ + 2 => rfl
  simp only [Layout.cover, a, b, d, e]; simp only [Layout.flip]; omega

theorem flip_jammed {L : Layout} {n : Nat} (J : L.Jammed n) : L.flip.Jammed n where
  hIn r c h := (J.vIn c r h).symm
  vIn r c h := (J.hIn c r h).symm
  disj r c := by rw [flip_cover]; exact J.disj c r
  noH r c hr hc := by simp only [flip_cover]; exact J.noV c r hc hr
  noV r c hr hc := by simp only [flip_cover]; exact J.noH c r hc hr

/-- **Theorem.** A jammed `n × n` board holds at least `(167 n² - 11000 n) / 900` straight trominoes. -/
theorem main (L : Layout) (n : Nat) (J : L.Jammed n) : 167 * ((n : Int) * n) - 11000 * n ≤ 900 * L.pieces n := by
  have pos : ∀ (n : Nat), 0 ≤ L.pieces n := by
    intro n
    have : tot n (fun _ _ => 0) ≤ L.pieces n := sum_le fun r _ => sum_le fun c _ => by simp only [Layout.b2i]; omega
    simpa [tot, sum_const] using this
  by_cases hn : n < 3
  · have := pos n
    match n, hn with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have F := flip_jammed J
  have h1 := half J
  have h2 := half F
  rw [cov_tot J, hv_tot J] at h1
  rw [cov_tot F, hv_tot F] at h2
  simp only [on_vv, ee_hh] at h1 h2
  have pf : L.flip.pieces (m+3) = L.pieces (m+3) := by
    show tot _ _ = tot _ _
    rw [tot_comm]; exact tot_congr fun r c _ _ => Int.add_comm _ _
  have e1 : tot (m+3) (fun r c => Layout.b2i (L.flip.H r c)) = tot (m+3) (fun r c => Layout.b2i (L.V r c)) := tot_comm _ _
  have e2 : tot (m+3) (fun r c => Layout.b2i (L.flip.V r c)) = tot (m+3) (fun r c => Layout.b2i (L.H r c)) := tot_comm _ _
  have e3 : tot (m+3) (fun r c => vv L.flip r c) = tot (m+3) (fun r c => hh L r c) := by
    rw [tot_comm]; refine tot_congr fun r c _ _ => ?_
    cases c <;> simp [vv, hh, flip_cover]
  have e4 : tot (m+3) (fun r c => hh L.flip r c) = tot (m+3) (fun r c => vv L r c) := by
    rw [tot_comm]; refine tot_congr fun r c _ _ => ?_
    cases r <;> simp [vv, hh, flip_cover]
  rw [pf, e1, e2, e3, e4] at h2
  simp only [bnd, cA, cB] at *
  push_cast at *
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul] at *
  have q : (m : Int) * (334 * m) = 334 * ((m : Int) * m) := by rw [Int.mul_left_comm]
  have q2 : (0:Int) ≤ (m : Int) * m := Int.mul_nonneg (by omega) (by omega)
  simp only [q] at *
  omega

end Jam

#print axioms Jam.main
