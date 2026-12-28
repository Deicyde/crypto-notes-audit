import Std

namespace Audit208

def bc : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => bc n k + bc n (k+1)

theorem edge (n : Nat) : bc n 0 = 1 := by cases n <;> rfl

theorem mark (n k : Nat) : (k+1)*bc (n+1) (k+1) = (n+1)*bc n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [bc]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      change 1*(bc (n+1) 0 + bc (n+1) 1) = (n+1+1)*bc (n+1) 0
      rw [edge]
      simp [edge] at h
      omega
    | succ k =>
      have h0 := ih k
      have h1 := ih (k+1)
      have e : bc (n+1) (k+1) = bc n k + bc n (k+1) := rfl
      have d : bc (n+2) (k+2) = bc (n+1) (k+1) + bc (n+1) (k+2) := rfl
      grind

theorem unmarked (n k : Nat) : k*bc (n+1) k + (n+1)*bc n k = (n+1)*bc (n+1) k := by
  cases k with
  | zero => simp [edge]
  | succ k =>
    rw [mark,← Nat.mul_add]
    rfl

def central (m : Nat) := bc (2*m) m

theorem central_step (m : Nat) :
    (m+1)*central (m+1) = 2*(2*m+1)*central m := by
  unfold central
  rw [Nat.mul_add,Nat.mul_one,mark]
  have h := unmarked (2*m) m
  grind

theorem central_lower (m : Nat) (hm : 0 < m) :
    (4^m)*(4^m) ≤ 4*m*central m*central m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases init : m = 0
    · subst m; decide
    have bound := ih (by omega)
    have eq := central_step m
    apply Nat.le_of_mul_le_mul_left (c := m+1) _ (by omega)
    calc
      _ = ((m+1)*16)*((4^m)*(4^m)) := by rw [Nat.pow_succ]; grind
      _ ≤ ((m+1)*16)*(4*m*central m*central m) := Nat.mul_le_mul_left _ bound
      _ ≤ ((m+1)*16)*(4*m*central m*central m) + 16*central m*central m := Nat.le_add_right _ _
      _ = 4*((m+1)*central (m+1))*((m+1)*central (m+1)) := by rw [eq]; grind
      _ = _ := by grind

theorem exceeds (m : Nat) (hm : 132*132 ≤ m) :
    132*4^m < (2*m+1)*central m := by
  have bound := central_lower m (by omega)
  have hp := Nat.pow_pos (a := 4) (n := m) (by decide)
  have pos : 0 < central m := by
    by_cases eq : central m = 0
    · rw [eq,Nat.mul_zero] at bound
      have := Nat.mul_pos hp hp
      omega
    omega
  have sq : (132*4^m)*(132*4^m) ≤ (2*m*central m)*(2*m*central m) := by
    calc
      _ = (132*132)*((4^m)*(4^m)) := by grind
      _ ≤ m*(4*m*central m*central m) := Nat.mul_le_mul hm bound
      _ = _ := by grind
  have le : 132*4^m ≤ 2*m*central m := by
    apply Classical.byContradiction
    intro h
    have hlt : 2*m*central m < 132*4^m := by omega
    have hself := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2*m*central m) (Nat.le_of_lt hlt))
      (Nat.mul_lt_mul_of_pos_left hlt (by omega))
    omega
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms edge
#print axioms mark
#print axioms unmarked
#print axioms central_step
#print axioms central_lower
#print axioms exceeds

end Audit208
