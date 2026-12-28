/-! An explicit finite run of the paper's Proposition 7.1.
Only the published, rounded constants are assumed in the stopping and tie arguments. -/
noncomputable section
open BigOperators Finset Matrix

namespace GowersFour.Rounds

variable {F G ι κ : Type} [Field F] [AddCommGroup G] [Fintype G] [Fintype κ]
variable {φ ψ : G → Matrix ι κ F}

def mass (φ : G → Matrix ι κ F) : ℕ :=
  ∑ a, ∑ b, (discrepancy φ a b).rank

theorem scaled (φ : G → Matrix ι κ F) :
    (mass φ : ℝ) = defect φ * (Fintype.card G : ℝ)^2 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [mass, Nat.cast_sum, defect, Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  field_simp

def Step (φ ψ : G → Matrix ι κ F) : Prop :=
  ψ.Odd ∧ defect ψ ≤ 3 / 4 * defect φ ∧ rankDist φ ψ ≤ 10^6 * defect φ

def Run (f : ℕ → G → Matrix ι κ F) : Prop :=
  (f 0).Odd ∧ ∀ j, Step (f j) (f (j + 1))

theorem smaller (h : Step φ ψ) : 4 * mass ψ ≤ 3 * mass φ := by
  have bound : (4:ℝ) * mass ψ ≤ 3 * mass φ := by
    rw [scaled, scaled, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [h.2.1]) (sq_nonneg _)
  exact_mod_cast bound

variable {f : ℕ → G → Matrix ι κ F}

theorem halving (h : Run f) (k : ℕ) : mass (f (3*k)) * 2^k ≤ mass (f 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have short : mass (f (3*(k+1))) * 2 ≤ mass (f (3*k)) := by
      have s := smaller (h.2 (3*k))
      have t := smaller (h.2 (3*k+1))
      have u := smaller (h.2 (3*k+1+1))
      rw [show 3*(k+1) = 3*k+1+1+1 by omega]
      omega
    rw [pow_succ', ← mul_assoc]
    exact (Nat.mul_le_mul_right _ short).trans ih

theorem stop (h : Run f) (k : ℕ) (enough : mass (f 0) < 2^k) :
    defect (f (3*k)) = 0 := by
  have zero : mass (f (3*k)) = 0 := by
    by_contra! bad
    have := Nat.le_mul_of_pos_left (2^k) (Nat.pos_of_ne_zero bad)
    exact (not_le.mpr enough) (this.trans (halving h k))
  have e := scaled (f (3*k))
  rw [zero, Nat.cast_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (by positivity)

theorem additive (perfect : defect φ = 0) (a b : G) : φ (a+b) = φ a + φ b := by
  rw [defect_eq, expect_eq_zero_iff_of_nonneg fun _ _ => by positivity] at perfect
  have := (expect_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).1
    (perfect a (mem_univ a)) b (mem_univ b)
  exact (sub_eq_zero.1 (rank_eq_zero_iff.1 (Nat.cast_eq_zero.1 this))).symm

def objective (u v : G → Matrix ι κ F) : ℝ := rankDist u v + 4000000 * defect v

theorem cost (h : Run f) (u : G → Matrix ι κ F) (k : ℕ) :
    objective u (f k) ≤ objective u (f 0) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_trans ?_ ih
    unfold objective
    linarith [rankDist_triangle u (f k) (f (k+1)), (h.2 k).2.1, (h.2 k).2.2]

/-- An equality chain cannot reach zero defect from positive defect. -/
theorem noLastTie (h : Run f) (u : G → Matrix ι κ F)
    (best : ∀ v, Function.Odd v → objective u (f 0) ≤ objective u v)
    (k : ℕ) (zero : defect (f k) = 0) : defect (f 0) = 0 := by
  induction k with
  | zero => exact zero
  | succ k ih =>
    have bound := (cost h u k).trans (best _ (h.2 k).1)
    unfold objective at bound
    apply ih
    linarith [rankDist_triangle u (f k) (f (k+1)), (h.2 k).2.2, defect_nonneg (f k)]

variable [Fintype ι] [Finite F] [Module F G]

theorem trajectory (odd : φ.Odd) : ∃ f, f 0 = φ ∧ Run f := by
  let T := {v : G → Matrix ι κ F // Function.Odd v}
  have next : ∀ u : T, ∃ v : T, Step u.val v.val := by
    intro u
    obtain ⟨v, hv, down, near⟩ := exists_correction u.property
    exact ⟨⟨v, hv⟩, hv, down, near⟩
  choose move good using next
  let path : ℕ → T := Nat.rec (motive := fun _ => T) ⟨φ, odd⟩ (fun _ v => move v)
  exact ⟨fun k => (path k).val, rfl, odd, fun k => good (path k)⟩

/-- Every minimizer at the borderline coefficient is additive. -/
theorem tiedMinimum (u : G → Matrix ι κ F) (odd : φ.Odd)
    (best : ∀ v, Function.Odd v → objective u φ ≤ objective u v) :
    ∀ a b, φ (a+b) = φ a + φ b := by
  obtain ⟨f, rfl, h⟩ := trajectory odd
  have zero := stop h _ (Nat.lt_pow_succ_log_self (b := 2) (by decide) _)
  exact additive (noLastTie h u best _ zero)

/-- Actual finite iteration, without minimizing a global objective. -/
theorem terminate (odd : φ.Odd) :
    ∃ L : G → Matrix ι κ F, (∀ a b, L (a + b) = L a + L b) ∧ rankDist φ L ≤ 4000000 * defect φ := by
  obtain ⟨f, rfl, h⟩ := trajectory odd
  have zero := stop h _ (Nat.lt_pow_succ_log_self (b := 2) (by decide) _)
  refine ⟨_, additive zero, ?_⟩
  have bound := cost h (f 0) (3*(Nat.log 2 (mass (f 0)) + 1))
  simpa only [objective, zero, mul_zero, add_zero, show rankDist (f 0) (f 0) = 0 by simp [rankDist],
    zero_add] using bound

end GowersFour.Rounds
end
