import Std
namespace Audit149

/-- Parity of the number of unordered pairs in a support of size t. -/
def q (t : Nat) : Int := if t % 4 < 2 then 0 else 1

def delta : Nat → Nat → Int
  | 0, t => q t
  | n+1, t => delta n (t+1) - delta n t

theorem step_two (t : Nat) : q (t+2) = 1 - q t := by
  unfold q
  split <;> split <;> omega

theorem delta_two (t : Nat) : delta 2 t = 1 - 2 * q (t+1) := by
  change q (t+2) - q (t+1) - (q (t+1) - q t) = _
  rw [step_two]
  omega

theorem repeat_step (j t : Nat) : delta (j+3) t = -2 * delta (j+1) (t+1) := by
  induction j generalizing t with
  | zero =>
    change delta 2 (t+1) - delta 2 t = -2 * (q (t+1+1) - q (t+1))
    rw [delta_two,delta_two]
    omega
  | succ j ih =>
    change delta (j+3) (t+1) - delta (j+3) t =
      -2 * (delta (j+1) (t+1+1) - delta (j+1) (t+1))
    rw [ih,ih]
    omega

theorem power_factor (k j t : Nat) (le : 2*k < j) :
    ∃ c : Int, delta j t = 2^k * c := by
  induction k generalizing j t with
  | zero => exact ⟨_,(Int.one_mul _).symm⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ : ∃ u, j = u+3 := ⟨j-3,by omega⟩
    subst j
    obtain ⟨c,hc⟩ := ih (u+1) (t+1) (by omega)
    refine ⟨-c,?_⟩
    rw [repeat_step,hc,Int.pow_succ]
    grind

/-- A coefficient of binomial(t,i) in the shifted interpolation receives
    contributions only from j ≥ i. Each is divisible by the required power. -/
theorem enough_twos (w i j a : Nat) (small : i ≤ j) (fits : j < 2*w) :
    ∃ c : Int, delta j a = 2^(i-w) * c := by
  by_cases h : i ≤ w
  · rw [Nat.sub_eq_zero_of_le h]
    exact ⟨_,(Int.one_mul _).symm⟩
  · exact power_factor _ _ _ (by omega)

theorem band (m w t : Nat) (le : w ≤ m) (hi : t ≤ 2*m) :
    (m-w+1 ≤ t ∧ t ≤ m+w ↔ ¬(m+w ≤ 2*m-t ∨ m+(w+1) ≤ t)) ∧
    (m-w+1 ≤ t → t ≤ m+w → t-(m-w+1) < 2*w) := by
  omega

#print axioms step_two
#print axioms delta_two
#print axioms repeat_step
#print axioms power_factor
#print axioms enough_twos
#print axioms band
end Audit149
