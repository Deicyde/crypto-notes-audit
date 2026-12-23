import Std

/- Core finite bookkeeping for the modified argument in Rounds.md.
   These proofs are independent of the upstream Mathlib development. -/
namespace PolyhedronAudit

-- Integer units are 2^(m-1) times the potential in the text.
def wt (m j : Nat) : Nat := if j = 0 then 0 else 11^(j-1) * 2^(m-j)

theorem drop (m j : Nat) (hj : j < m) : 11 * wt m j ≤ 2 * wt m (j+1) := by
  cases j with
  | zero => simp [wt]
  | succ j =>
    have h : m-(j+1) = m-(j+2)+1 := by omega
    simp only [wt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h, Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)

theorem unit_le (m j : Nat) (hj : j < m) : 2^(m-1) ≤ wt m (j+1) := by
  induction j with
  | zero => simp [wt]
  | succ j ih =>
    have := drop m (j+1) hj
    have := ih (by omega)
    omega

-- A triple gives one element's contributions before the round and in
-- the two possible windows. Excluded elements cost zero in both windows.
inductive Triple (m : Nat) : Nat × Nat × Nat → Prop
  | discard (a) : Triple m (a,0,0)
  | left (j) (hj : j < m) : Triple m (wt m (j+1), wt m j, wt m (j+1))
  | right (j) (hj : j < m) : Triple m (wt m (j+1), wt m (j+1), wt m j)

theorem each (m a b c : Nat) (h : Triple m (a,b,c)) : 11 * (b+c) ≤ 13*a := by
  cases h with
  | discard => omega
  | left j hj => have := drop m j hj; omega
  | right j hj => have := drop m j hj; omega

def totals : List (Nat × Nat × Nat) → Nat × Nat × Nat
  | [] => (0,0,0)
  | (a,b,c)::xs =>
    let t := totals xs
    (a+t.1, b+t.2.1, c+t.2.2)

theorem both (m : Nat) (xs : List (Nat × Nat × Nat)) (h : ∀ x ∈ xs, Triple m x) :
    11 * ((totals xs).2.1 + (totals xs).2.2) ≤ 13 * (totals xs).1 := by
  induction xs with
  | nil => simp [totals]
  | cons x xs ih =>
    rcases x with ⟨a,b,c⟩
    have := each m a b c (h _ (by simp))
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [totals]
    omega

theorem choose (m : Nat) (xs : List (Nat × Nat × Nat)) (h : ∀ x ∈ xs, Triple m x) :
    22 * min (totals xs).2.1 (totals xs).2.2 ≤ 13 * (totals xs).1 := by
  have := both m xs h
  omega

theorem repeated (p : Nat → Nat) (N : Nat) (h : ∀ i < N, 22*p (i+1) ≤ 13*p i) :
    22^N*p N ≤ 13^N*p 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    calc
      _ = 22^n * (22*p (n+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 22^n * (13*p n) := Nat.mul_le_mul_left _ (h n (by omega))
      _ = 13 * (22^n*p n) := by ac_rfl
      _ ≤ 13 * (13^n*p 0) := Nat.mul_le_mul_left _ (ih (fun i hi => h i (by omega)))
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem numeric :
    22^7 * 2^2 > 13^7 * 11^2 ∧ 11*(112+16) + 2*256 < 11*256 := by decide

#print axioms drop
#print axioms unit_le
#print axioms each
#print axioms both
#print axioms choose
#print axioms repeated
#print axioms numeric
end PolyhedronAudit
