import Std

namespace Carries

/-- Every unordered pair of distinct error positions contributes its two low bits multiplied. -/
def pairs : List Nat → Nat
  | [] => 0
  | x :: xs => x % 2 * (xs.map (· % 2)).sum + pairs xs

def high (xs : List Nat) : Nat := (xs.map (· / 2)).sum

theorem low_sum (xs : List Nat) : (xs.map (· % 2)).sum % 2 = xs.sum % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem high_sum (xs : List Nat) : (high xs + pairs xs) % 2 = xs.sum / 2 % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : high (x :: xs) = x / 2 + high xs := by
      simp [high]
    rw [h, pairs, List.sum_cons]
    have l := low_sum xs
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with hx | hx
    · rw [hx, Nat.zero_mul]
      omega
    · rw [hx, Nat.one_mul]
      omega

theorem table_sum (rows : List (List Nat)) (h : ∀ x ∈ rows, x.sum % 4 = 2) :
    ((rows.map high).sum + (rows.map pairs).sum) % 2 = rows.length % 2 := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have e := h x List.mem_cons_self
    have s := high_sum x
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem impossible (rows : List (List Nat)) (h : ∀ x ∈ rows, x.sum % 4 = 2)
    (odd : rows.length % 2 = 1) (h₁ : (rows.map high).sum % 2 = 0)
    (h₂ : (rows.map pairs).sum % 2 = 0) : False := by
  have t := table_sum rows h
  omega

#print axioms high_sum
#print axioms table_sum
#print axioms impossible
end Carries
