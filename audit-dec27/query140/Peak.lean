import Std

namespace Audit140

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

theorem adjacent (n k : Nat) : (k+1)*bc n (k+1) + k*bc n k = n*bc n k := by
  cases n with
  | zero => cases k <;> simp [bc]
  | succ n =>
    rw [mark, Nat.add_comm]
    exact unmarked n k

theorem increasing (n k : Nat) (h : k < n/2) : bc n k ≤ bc n (k+1) := by
  have eq := adjacent n k
  have le := Nat.mul_le_mul_right (bc n k) (show (k+1)+k ≤ n by omega)
  rw [Nat.add_mul] at le
  apply Nat.le_of_mul_le_mul_left (c := k+1) _ (by omega)
  omega

theorem decreasing (n k : Nat) (h : n/2 ≤ k) : bc n (k+1) ≤ bc n k := by
  have eq := adjacent n k
  have le := Nat.mul_le_mul_right (bc n k) (show n ≤ (k+1)+k by omega)
  rw [Nat.add_mul] at le
  apply Nat.le_of_mul_le_mul_left (c := k+1) _ (by omega)
  omega

theorem peak (n k : Nat) : bc n k ≤ bc n (n/2) := by
  suffices ∀ d j, j ≤ n/2+d → n/2 ≤ j+d → bc n j ≤ bc n (n/2) from
    this (n+k) k (by omega) (by omega)
  intro d
  induction d with
  | zero =>
    intro j h g
    rw [show j = n/2 by omega]
    exact Nat.le_refl _
  | succ d ih =>
    intro j h g
    by_cases left : j < n/2
    · exact Nat.le_trans (increasing n j left) (ih (j+1) (by omega) (by omega))
    by_cases mid : j = n/2
    · rw [mid]; exact Nat.le_refl _
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    exact Nat.le_trans (decreasing n i (by omega)) (ih i (by omega) (by omega))

theorem even_bound (m : Nat) :
    (2*m+1)*central m*central m ≤ 2^(2*m)*2^(2*m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have eq := central_step m
    apply Nat.le_of_mul_le_mul_left (c := (m+1)*(m+1)) _ (by grind)
    calc
      _ = (2*m+3)*((m+1)*central (m+1))*((m+1)*central (m+1)) := by grind
      _ = (4*(2*m+3)*(2*m+1))*((2*m+1)*central m*central m) := by rw [eq]; grind
      _ ≤ (16*(m+1)*(m+1))*(2^(2*m)*2^(2*m)) := by
        have h : 4*(2*m+3)*(2*m+1) + 4 = 16*(m+1)*(m+1) := by grind
        exact Nat.mul_le_mul (by omega) ih
      _ = _ := by rw [show 2*(m+1) = 2*m+2 by omega, Nat.pow_succ,Nat.pow_succ]; grind

theorem odd_bridge (m : Nat) : central (m+1) = 2*bc (2*m+1) m := by
  have e := mark (2*m+1) m
  change (m+1)*central (m+1) = _ at e
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m+1 by omega)
  grind

theorem peak_bound (n : Nat) :
    (n+1)*bc n (n/2)*bc n (n/2) ≤ 2^n*2^n := by
  let m := n/2
  rcases show n = 2*m ∨ n = 2*m+1 by dsimp [m]; omega with he | ho
  · have h := even_bound m
    change (n+1)*bc n m*bc n m ≤ 2^n*2^n
    rw [he]
    exact h
  · have h := even_bound (m+1)
    rw [odd_bridge,show 2*(m+1) = n+1 by omega,Nat.pow_succ, ← ho] at h
    change (n+1)*bc n m*bc n m ≤ 2^n*2^n
    have q : 4*((n+1)*bc n m*bc n m) + 4*bc n m*bc n m ≤ 4*(2^n*2^n) := by grind
    omega

#print axioms edge
#print axioms mark
#print axioms unmarked
#print axioms central_step
#print axioms adjacent
#print axioms increasing
#print axioms decreasing
#print axioms peak
#print axioms even_bound
#print axioms odd_bridge
#print axioms peak_bound

end Audit140
