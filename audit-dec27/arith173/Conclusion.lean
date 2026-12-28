import LiteralInput
import Zero
import Witness

/- One pair of arithmetic formulas and all the budgets. Only the
large-input threshold and exponent depend on the target problem. -/
namespace ArithCheck173
open Complexity DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable
open scoped FirstOrder

def Same (P : Arithmetic.Formula 2) (d a : ℕ) (Q : Arithmetic.Formula 2) (k : ℕ) : Prop :=
  (Nonempty (Reduction P a Q k) ↔ Nonempty (SearchReduction (eta d a) Q k)) ∧
  (Nonempty (Reduction P a Q k) ↔ Nonempty (SearchReduction (trimmedEta d a) Q k)) ∧
  (Nonempty (Reduction P a Q k) ↔ Nonempty (SearchReduction (coded (etaFamily d) a) Q k))

def SameFixed (P : Arithmetic.Formula 2) (d a : ℕ) (Q : Arithmetic.Formula 2) (k b : ℕ) : Prop :=
  (FixedP P a Q k b ↔ Fixed (eta d a) Q k b) ∧
  (FixedP P a Q k b ↔ Fixed (trimmedEta d a) Q k b) ∧
  (FixedP P a Q k b ↔ Fixed (coded (etaFamily d) a) Q k b)

def Hard (P : Arithmetic.Formula 2) (d : ℕ) : Prop :=
  ∀ Q : Arithmetic.Formula 2, IsSigma 1 Q → ProvesTotal (d+1) Q →
    ∃ (ε : ℝ) (a₀ : ℕ), 0 < ε ∧ 0 < a₀ ∧ ∀ a k, a₀ ≤ a →
      (Reduction P a Q k → (a : ℝ)^ε ≤ k) ∧
      (SearchReduction (eta d a) Q k → (a : ℝ)^ε ≤ k) ∧
      (SearchReduction (trimmedEta d a) Q k → (a : ℝ)^ε ≤ k) ∧
      (SearchReduction (coded (etaFamily d) a) Q k → (a : ℝ)^ε ≤ k)

variable {P : Arithmetic.Formula 2} {d : ℕ} {unsat : Arithmetic.Formula 1}

theorem same (h : Realization d P unsat) (a : ℕ) (ha : a ≠ 0)
    (Q : Arithmetic.Formula 2) (k : ℕ) : Same P d a Q k := by
  have : NeZero a := ⟨ha⟩
  obtain ⟨S⟩ := full a d
  have exactCost : Nonempty (Reduction P a Q k) ↔ Nonempty (SearchReduction (eta d a) Q k) :=
    ⟨fun r => r.elim (h.problem.searchReduction ha),
      Nonempty.map (toProblem S.E (fun α => h.overNat α a))⟩
  exact ⟨exactCost,exactCost.trans (reductions d a Q k),
    exactCost.trans (all_reductions d a Q k).1.symm⟩

/-- Numerical conversion used by the final step of the upstream search separation. -/
theorem convert_bound {c a k : ℕ} (large : 3^c+1 ≤ a) (bound : a ≤ (k+2)^c) :
    (a : ℝ) ^ ((2 * (c+1) : ℕ) : ℝ)⁻¹ ≤ k := by
  have two : 2 ≤ k := by
    by_contra small
    have := Nat.pow_le_pow_left (show k + 2 ≤ 3 by omega) c
    omega
  have power : a ≤ k ^ (2 * (c + 1)) := calc
    a ≤ (k + 2) ^ (c + 1) := bound.trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ (k ^ 2) ^ (c + 1) := Nat.pow_le_pow_left (by nlinarith) _
    _ = _ := by rw [pow_mul]
  rw [← Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (show 2 * (c + 1) ≠ 0 by omega)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast power) (by positivity)

theorem simultaneous (h : Realization d P unsat) : Hard P d := by
  intro Q hQ total
  obtain ⟨c,hard⟩ := h.problem.hard hQ total
  refine ⟨((2 * (c+1) : ℕ) : ℝ)⁻¹,3^c+1,by positivity,Nat.succ_pos _,fun a k large => ?_⟩
  have b := fun r : Reduction P a Q k => convert_bound large (hard _ _ r)
  obtain ⟨t,s,u⟩ := same h a (Nat.ne_of_gt ((Nat.succ_pos _).trans_le large)) Q k
  exact ⟨b,fun r => (t.mpr ⟨r⟩).elim b,fun r => (s.mpr ⟨r⟩).elim b,fun r => (u.mpr ⟨r⟩).elim b⟩

theorem precise (d : ℕ) : ∃ P unsat, Realization d P unsat ∧
    IsSigma 1 P ∧ EasyToCheck P ∧ IsSigma 1 unsat ∧
    (T₂ (d+2) ⊨ᵇ ∀' unsat) ∧ ¬(T₂ (d+1) ⊨ᵇ ∀' unsat) ∧
    ProvesTotal (d+2) P ∧ ¬ProvesTotal (d+1) P ∧
    (∀ (a : ℕ), a ≠ 0 → ∀ Q k, Same P d a Q k ∧ ∀ b, SameFixed P d a Q k b) ∧
    (∀ Q k, Nonempty (Reduction P 0 Q k) ∧ IsEmpty (SearchReduction (eta d 0) Q k)) ∧
    Hard P d := by
  obtain ⟨P,unsat,h⟩ := precise_problem d
  refine ⟨P,unsat,h,h.problem.problem_sigma,h.problem.easy,h.problem.sentence_sigma,h.strict.1,
    h.strict.2,h.total,h.lower,fun a ha Q k => ⟨same h a ha Q k,fixed_equivalence h ha Q k⟩,
    fun Q k => ⟨⟨zero_reduction ?_ Q k⟩,no_native_reduction d Q k⟩,simultaneous h⟩
  intro α
  exact (h.overNat α 0 0).mpr ((answer_zero d α 0).mpr rfl)

#print axioms same
#print axioms convert_bound
#print axioms simultaneous
#print axioms precise
end ArithCheck173
