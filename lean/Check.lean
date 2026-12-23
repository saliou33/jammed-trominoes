import Cert
/-! The finite part: labels of a cell, the rules for one row, and the kernel check of the certificate. -/
namespace Jam

def dn : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | _ => 0

def okCol (d l : Nat) : Bool :=
  if d == 4 then l == 3 else if d == 3 then l == 4 else
  l == 2 || l == 5 || l == 6 || l == 7 || (d == 0 && l == 0) || (d == 1 && l == 1)
def okPair (l l' : Nat) : Bool := (l == 5) == (l' == 6) && (l == 6) == (l' == 7)
def okTri (a b c : Nat) : Bool := !(decide (a < 2) && decide (b < 2) && decide (c < 2))

theorem dn_lt (l : Nat) : dn l < 5 := by unfold dn; split <;> omega

/-- everything about one cell as a function of booleans -/
def labB (h h2 h3 v v2 v3 u : Bool) : Nat :=
  if h then 5 else if h2 then 6 else if h3 then 7 else if v then 2 else if v2 then 3 else if v3 then 4 else if u then 1 else 0
def cntB (h h2 h3 v v2 v3 : Bool) : Nat := h.toNat + h2.toNat + h3.toNat + v.toNat + v2.toNat + v3.toNat

theorem colB : ∀ h h2 h3 v v2 v3 u g g2 g3 w : Bool, cntB h h2 h3 v v2 v3 ≤ 1 → cntB g g2 g3 w v v2 ≤ 1 →
    (u = true → cntB h h2 h3 v v2 v3 = 0 → cntB g g2 g3 w v v2 ≠ 0) →
    okCol (dn (labB h h2 h3 v v2 v3 u)) (labB g g2 g3 w v v2 (cntB h h2 h3 v v2 v3 == 0)) = true := by decide
theorem col0B : ∀ h h2 h3 v : Bool, okCol 0 (labB h h2 h3 v false false false) = true := by decide
theorem pairB : ∀ h h2 h3 v v2 v3 u g w w2 w3 x : Bool, cntB h h2 h3 v v2 v3 ≤ 1 → cntB g h h2 w w2 w3 ≤ 1 →
    okPair (labB h h2 h3 v v2 v3 u) (labB g h h2 w w2 w3 x) = true := by decide
theorem emptyB : ∀ h h2 h3 v v2 v3 u : Bool, (labB h h2 h3 v v2 v3 u < 2 ↔ cntB h h2 h3 v v2 v3 = 0) := by decide
theorem oneB : ∀ h h2 h3 v v2 v3 u : Bool, (labB h h2 h3 v v2 v3 u = 1 ↔ (u = true ∧ cntB h h2 h3 v v2 v3 = 0)) := by decide
theorem covB : ∀ h h2 h3 v v2 v3 u : Bool, cntB h h2 h3 v v2 v3 ≤ 1 →
    (if 2 ≤ labB h h2 h3 v v2 v3 u then 1 else 0) = cntB h h2 h3 v v2 v3 := by decide
theorem hB : ∀ h h2 h3 v v2 v3 u : Bool, cntB h h2 h3 v v2 v3 ≤ 1 → (labB h h2 h3 v v2 v3 u = 5 ↔ h = true) := by decide
theorem vB : ∀ h h2 h3 v v2 v3 u : Bool, cntB h h2 h3 v v2 v3 ≤ 1 → (labB h h2 h3 v v2 v3 u = 2 ↔ v = true) := by decide

/-! ## The certificate -/

def look (t : List (List Int)) (i j : Nat) : Int := (t.getD i []).getD j 0
def pot (a b c d : Nat) : Int := (((piL.getD d []).getD c []).getD b []).getD a 0
def ph1 (a b : Nat) : Int := look phiL1 a b
def ph2 (a b : Nat) : Int := look phiL2 a b
def cv (l : Nat) : Int := if 2 ≤ l then 1 else 0
def hv (l : Nat) : Int := (if l = 2 then 1 else 0) - (if l = 5 then 1 else 0)
def on (l : Nat) : Int := if l = 1 then 1 else 0
def ee (l l' : Nat) : Int := if l < 2 ∧ l' < 2 then 1 else 0

/-- price of a row word -/
def cost (a b c d : Nat) : Int :=
  150 * (cv a + cv b + cv c + cv d) - 3 * cA * (hv a + hv b + hv c + hv d)
  - cB * (3 * (on a + on b + on c + on d) - 4 * (ee a b + ee b c + ee c d))
  + (ph1 a b - ph1 b c) + (ph2 a b - ph2 c d)

def check : Bool :=
  (List.range 5).all fun p => (List.range 8).all fun a => !okCol p a ||
  (List.range 5).all fun q => (List.range 8).all fun b => !(okCol q b && okPair a b) ||
  (List.range 5).all fun r => (List.range 8).all fun c => !(okCol r c && okPair b c && okTri a b c) ||
  (List.range 5).all fun s => (List.range 8).all fun d => !(okCol s d && okPair c d && okTri b c d) ||
  decide (bnd ≤ cost a b c d + pot (dn a) (dn b) (dn c) (dn d) - pot p q r s)

set_option maxRecDepth 100000 in
theorem check_ok : check = true := by decide +kernel

theorem cert {p q r s a b c d : Nat} (hp : p < 5) (hq : q < 5) (hr : r < 5) (hs : s < 5)
    (ha : a < 8) (hb : b < 8) (hc : c < 8) (hd : d < 8)
    (c1 : okCol p a = true) (c2 : okCol q b = true) (c3 : okCol r c = true) (c4 : okCol s d = true)
    (p1 : okPair a b = true) (p2 : okPair b c = true) (p3 : okPair c d = true)
    (t1 : okTri a b c = true) (t2 : okTri b c d = true) :
    bnd ≤ cost a b c d + pot (dn a) (dn b) (dn c) (dn d) - pot p q r s := by
  have h := check_ok
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  have h := (h p hp a ha).resolve_left (by simp [c1])
  have h := (h q hq b hb).resolve_left (by simp [c2, p1])
  have h := (h r hr c hc).resolve_left (by simp [c3, p2, t1])
  have h := (h s hs d hd).resolve_left (by simp [c4, p3, t2])
  exact of_decide_eq_true h

theorem pot_bd : ∀ a < 5, ∀ b < 5, ∀ c < 5, ∀ d < 5, -700 ≤ pot a b c d ∧ pot a b c d ≤ 700 := by decide +kernel
theorem ph1_bd : ∀ a < 8, ∀ b < 8, -160 ≤ ph1 a b ∧ ph1 a b ≤ 160 := by decide +kernel
theorem ph2_bd : ∀ a < 8, ∀ b < 8, -160 ≤ ph2 a b ∧ ph2 a b ≤ 160 := by decide +kernel

end Jam
