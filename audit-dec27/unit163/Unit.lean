import Std

namespace Unit163

theorem one (T s k p : Nat) :
    let H := (s+1)^k * p
    let H' := (max s 1)^(max k 1) * (2^(k+1) * p)
    (T+1)*H ≤ max T 1 * H' ∧ H ≤ H' := by
  have h : (s+1)^k * p ≤ (max s 1)^(max k 1) * (2^k * p) := by
    have z := Nat.pow_le_pow_left (show s+1 ≤ max s 1 * 2 by omega) k
    rw [Nat.mul_pow] at z
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right p (Nat.le_trans z
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k 1))))
  have id : (max s 1)^(max k 1) * (2^(k+1) * p) = 2 * ((max s 1)^(max k 1) * (2^k * p)) := by
    rw [Nat.pow_succ 2, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2, Nat.mul_left_comm _ 2]
  dsimp
  rw [id]
  constructor
  · rw [← Nat.mul_assoc (max T 1)]
    exact Nat.mul_le_mul (by omega) h
  · omega

theorem back (T s k p : Nat) :
    let H := (s+1)^k * p
    let H' := (max s 1)^k * p
    max T 1 * H' ≤ (T+1)*H ∧ H' ≤ H := by
  have h := Nat.mul_le_mul_right p (Nat.pow_le_pow_left (show max s 1 ≤ s+1 by omega) k)
  exact ⟨Nat.mul_le_mul (by omega) h, h⟩

#print axioms one
#print axioms back
end Unit163

namespace Unit163

variable {P Q : Type} (M : P → List Bool → Bool → Nat → Nat → Prop)
  (R : Q → List Bool → Bool → Nat → Nat → Prop) (Poly : (Nat → Nat) → Prop)

def Added : Prop :=
  ∃ k : Nat, ∀ a, ∃ b p, Poly p ∧ ∀ x y T s, M a x y T s →
    let H := (s+1)^k * p x.length
    R b x y ((T+1)*H) H

def Charged : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ ∀ a, ∃ b p, Poly p ∧ ∀ x y T s, M a x y T s →
    let H := (max s 1)^k * p x.length
    R b x y (max T 1 * H) H

theorem equiv (scale : ∀ n : Nat, ∀ p, Poly p → Poly (fun i => n * p i))
    (mono : ∀ b x y T s t u, R b x y T s → T ≤ t → s ≤ u → R b x y t u) :
    Added M R Poly ↔ Charged M R Poly := by
  constructor
  · rintro ⟨k, sims⟩
    refine ⟨max k 1, Nat.le_max_right _ _, fun a => ?_⟩
    obtain ⟨b, p, poly, sim⟩ := sims a
    refine ⟨b, _, scale (2^(k+1)) p poly, fun x y T s h => ?_⟩
    obtain ⟨t, u⟩ := one T s k (p x.length)
    exact mono _ _ _ _ _ _ _ (sim x y T s h) t u
  · rintro ⟨k, _, sims⟩
    refine ⟨k, fun a => ?_⟩
    obtain ⟨b, p, poly, sim⟩ := sims a
    refine ⟨b, p, poly, fun x y T s h => ?_⟩
    obtain ⟨t, u⟩ := back T s k (p x.length)
    exact mono _ _ _ _ _ _ _ (sim x y T s h) t u

#print axioms equiv
end Unit163
