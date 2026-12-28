import Std

namespace TwoCoordinates

/-- The q − 2 copies of one standard vector contribute a number from 0 to q − 2. -/
def reach (q x shift : Nat) : Prop :=
  ∃ j, j < q - 1 ∧ (j + shift) % q = x

theorem reach_iff {q x a : Nat} (hq : 5 ≤ q) (hx : x < q) (ha : a < q) :
    reach q x a ↔ (x + 1) % q ≠ a := by
  constructor
  · rintro ⟨j,hj,he⟩
    by_cases hl : j + a < q
    all_goals first | rw [Nat.mod_eq_of_lt hl] at he
                    | rw [Nat.mod_eq_sub_mod (by omega : q ≤ j + a), Nat.mod_eq_of_lt (by omega : j + a - q < q)] at he
    all_goals
      by_cases hl' : x + 1 < q
      · rw [Nat.mod_eq_of_lt hl']
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x + 1), Nat.mod_eq_of_lt (by omega)]
        omega
  · intro h
    by_cases hl : x + 1 < q
    all_goals first | rw [Nat.mod_eq_of_lt hl] at h
                    | rw [Nat.mod_eq_sub_mod (by omega : q ≤ x + 1), Nat.mod_eq_of_lt (by omega : x + 1 - q < q)] at h
    all_goals
      by_cases le : a ≤ x
      · exact ⟨x - a, by omega, by rw [Nat.sub_add_cancel le, Nat.mod_eq_of_lt hx]⟩
      · refine ⟨q + x - a, by omega, ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hx]

def via (q x y a b : Nat) : Prop :=
  reach q x a ∧ reach q y b

def first (q x y : Nat) : Prop :=
  via q x y 0 0 ∨ via q x y 1 1 ∨ via q x y 1 (q-1) ∨ via q x y 2 0

def second (q x y : Nat) : Prop :=
  via q x y 0 0 ∨ via q x y 1 1 ∨ via q x y 2 (q-2) ∨ via q x y 3 (q-1)

theorem first_iff {q x y : Nat} (hq : 5 ≤ q) (hx : x < q) (hy : y < q) :
    first q x y ↔ ¬(x = 0 ∧ y = q-1) := by
  unfold first via
  have xiff (a : Nat) (ha : a < q) := reach_iff hq hx ha
  have yiff (a : Nat) (ha : a < q) := reach_iff hq hy ha
  rw [xiff 0 (by omega), xiff 1 (by omega), xiff 2 (by omega),
      yiff 0 (by omega), yiff 1 (by omega), yiff (q-1) (by omega)]
  by_cases hx' : x + 1 < q
  all_goals first | rw [Nat.mod_eq_of_lt hx']
                  | rw [Nat.mod_eq_sub_mod (by omega : q ≤ x + 1), Nat.mod_eq_of_lt (by omega : x + 1 - q < q)]
  all_goals
    by_cases hy' : y + 1 < q
    · rw [Nat.mod_eq_of_lt hy']
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ y + 1), Nat.mod_eq_of_lt (by omega)]
      omega

theorem second_all {q x y : Nat} (hq : 5 ≤ q) (hx : x < q) (hy : y < q) :
    second q x y := by
  unfold second via
  have xiff (a : Nat) (ha : a < q) := reach_iff hq hx ha
  have yiff (a : Nat) (ha : a < q) := reach_iff hq hy ha
  rw [xiff 0 (by omega), xiff 1 (by omega), xiff 2 (by omega), xiff 3 (by omega),
      yiff 0 (by omega), yiff 1 (by omega), yiff (q-2) (by omega), yiff (q-1) (by omega)]
  omega

#print axioms reach_iff
#print axioms first_iff
#print axioms second_all
end TwoCoordinates
