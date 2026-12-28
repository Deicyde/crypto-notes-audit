import Witness

namespace Audit208

theorem add_alt (n : Nat) (f g : Cube n → Int) (m z : Cube n) :
    alt n (fun x => f x + g x) m z = alt n f m z + alt n g m z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,m⟩ := m
    obtain ⟨a,z⟩ := z
    cases b <;> simp only [alt, Bool.false_eq_true, ite_false, ite_true, ih] <;> omega

theorem table_alt (n : Nat) (r : Fin 5 → Cube n) (m z : Cube n) :
    alt n (table n r) m z = total (fun i => alt n (atom n (r i)) m z) := by
  unfold table
  simp only [total,add_alt]

theorem table_full (n : Nat) (r : Fin 5 → Cube n) (h : Good n r)
    (m z : Cube n) (hm : wt n m = n) : alt n (table n r) m z = 5 := by
  rw [table_alt]
  simp only [total, fun r => atom_full n r m z hm, h.even]
  decide

theorem count_face (b : Fin 5 → Bool) (h : two b) (a : Bool) :
    total (fun i => if b i = a then if a then -1 else 1 else 0) = if a then -2 else 3 := by
  have entry (x : Bool) : (if x = a then if a then -1 else 1 else 0 : Int) =
      (if a then 0 else 1) - (if x then 1 else 0) := by cases x <;> cases a <;> decide
  simp only [two,total] at h
  simp only [total,entry]
  cases a <;> simp <;> omega

theorem table_face (n : Nat) (r : Fin 5 → Cube n) (h : Good n r)
    (m z : Cube n) (hm : wt n m + 1 = n) :
    alt n (table n r) m z = if fixedBit n m z then -2 else 3 := by
  rw [table_alt]
  simp only [fun x => atom_face n x m z hm, h.even]
  exact count_face _ (selected n r h.columns m hm) _

theorem local_choice (j : Nat) (m z : Cube (j+4)) (hm : wt (j+4) m = j+3) :
    ∃ p : Int, (p = 2 ∨ p = 3) ∧ p ∣ alt (j+4) (table (j+4) (rows j)) m z := by
  rw [table_face _ _ (rows_good j) m z (by omega)]
  cases fixedBit (j+4) m z
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩

/-- The two parallel faces rule out any one characteristic, including zero. -/
theorem no_fixed_choice (j : Nat) (p : Int) (hp : 0 ≤ p) (hne : p ≠ 1) :
    ¬Low (j+4) (j+3) p (table (j+4) (rows j)) := by
  intro lo
  have pass := (criterion _ _ _ _).mp lo
  let m : Cube (j+4) := (false,ones (j+3))
  have hw : wt (j+4) m = j+3 := by
    change 0 + wt (j+3) (ones (j+3)) = j+3
    rw [ones_wt,Nat.zero_add]
  have both (a : Bool) : p ∣ (if a then -2 else 3) := by
    have g := pass m (a,zeros (j+3)) hw
    rw [table_face _ _ (rows_good j) m _ (by omega)] at g
    exact g
  have l : p ∣ 3 := both false
  have r : p ∣ -2 := both true
  exact hne (Int.eq_one_of_dvd_one hp (Int.dvd_add l r))

theorem next_degree (j : Nat) (p : Int) :
    Low (j+4) (j+4) p (table (j+4) (rows j)) ↔ p ∣ 5 := by
  constructor
  · intro h
    have div := h (ones (j+4)) (Nat.le_of_eq (ones_wt _).symm)
    rwa [table_full _ _ (rows_good j) _ _ (ones_wt _)] at div
  · intro h m hm
    have b := wt_le (j+4) m
    rwa [table_full _ _ (rows_good j) _ _ (by omega)]

theorem full_numerators (j : Nat) :
    let n := j+4
    let f := table n (rows j)
    alt n f (ones n) (zeros n) = 5 ∧
    alt n (fun x => 1 - f x - f x) (ones n) (zeros n) = -10 := by
  dsimp only
  have h := table_full _ _ (rows_good j) _ (zeros (j+4)) (ones_wt _)
  refine ⟨h,?_⟩
  rw [positive_sign _ _ _ _ (by rw [ones_wt]; omega),h]
  decide

#print axioms add_alt
#print axioms table_alt
#print axioms table_full
#print axioms count_face
#print axioms table_face
#print axioms local_choice
#print axioms no_fixed_choice
#print axioms next_degree
#print axioms full_numerators

end Audit208
