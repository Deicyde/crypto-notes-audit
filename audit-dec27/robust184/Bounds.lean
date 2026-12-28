import Std
namespace Robust184

/-- Avoiding square roots in the incidence estimate. -/
theorem root_bound (l N s : Nat) (pos : 1 ≤ l)
    (moment : l^2 * s^2 ≤ 4*N^4 + 4*s*N^2) :
    l^2 * s ≤ (2*l+3)*N^2 := by
  let t := l^2 * s
  have upper : t*t ≤ 4*l^2*N^4 + 4*t*N^2 := by
    have h := Nat.mul_le_mul_left (l^2) moment
    unfold t
    grind
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le pos
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show (2*l+3)*N^2 + 1 ≤ t from h)
  have eq : t*t = 4*l^2*N^4 + 4*t*N^2 +
        (4*k+1)*N^4 + (4*l+2)*N^2*(u+1) + (u+1)^2 := by
    rw [hu,hk]
    grind
  have : 0 < (u+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  omega

/-- At most 6/q of rows can be discarded on a good third block.
At most 4/q of third blocks are discarded. -/
theorem total_bound (l n good dropped bad : Nat)
    (success : l^2*good ≤ (2*l+3)*n) (rows : l^2*dropped ≤ 6*n)
    (third : l^2*bad ≤ 4*n) :
    l^2*(good+dropped+bad) ≤ (2*l+13)*n := by
  rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]
  rw [Nat.add_mul] at success
  omega

theorem numeric (l : Nat) (big : 2^23 ≤ l) :
    (2*l+13)*2^42 < (2^20+1)*l^2 := by
  have h := Nat.mul_le_mul_right l big
  rw [Nat.pow_two]
  omega

/-- The three independent consistency comparisons and two vanishing
checks suffice. A pointwise union bound, with no independence assumption
on the five failure events. -/
theorem pointwise (c₁ c₂ c₃ v w same : Bool)
    (link : c₁ = false → c₂ = false → c₃ = false → v = false → w = false → same = true) :
    1 ≤ c₁.toNat + c₂.toNat + c₃.toNat + v.toNat + w.toNat + same.toNat := by
  cases c₁ <;> cases c₂ <;> cases c₃ <;> cases v <;> cases w <;> simp_all <;> omega

theorem reject (scale hits shared paper formal : Nat)
    (coupled : scale ≤ hits + shared + paper + formal)
    (rare : 2^42 * hits < (2^20+1)*scale) :
    12499997*8*scale < 100000000 * (shared+paper+formal) := by omega

/-- If the first verifier rejects with probability at most 2^-52,
the other's rejection still exceeds 0.12499997. -/
theorem transfer (scale hits shared paper formal : Nat)
    (coupled : scale ≤ hits + shared + paper + formal)
    (rare : 2^42 * hits < (2^20+1)*scale)
    (small : 2^52 * (shared+paper) ≤ 8*scale) :
    12499997*8*scale < 100000000 * (shared+formal) := by omega

#print axioms root_bound
#print axioms total_bound
#print axioms numeric
#print axioms pointwise
#print axioms reject
#print axioms transfer
end Robust184
