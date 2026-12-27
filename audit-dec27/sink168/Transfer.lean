import Shared.Probability.Conditioning
import UniqueSink.LowerBounds.Parameters

/-! Event E is on the instance before mapping to the actual query input.
No assumption of independence or recoverability of E from the input. -/

noncomputable section
namespace UniqueSink.Audit
open Real

variable {I X D : Type} {μ : Law I} {E : I → Prop} {f : I → X}
  {A : Law D} {win paid : X → D → Prop} {u : ℝ}

/-- Even if the cost is bounded only on E, joint control of success
and cost for each deterministic tree suffices. -/
theorem promised (positive : 0 < μ.pr E)
    (joint : ∀ d ∈ A.support, (μ.map f).pr (fun x => win x d ∧ paid x d) ≤ u)
    (budget : ∀ i, E i → ∀ d ∈ A.support, win (f i) d → paid (f i) d) :
    (((μ.cond E).map f).ex fun x => A.pr (win x)) ≤ u / μ.pr E := by
  classical
  refine (Law.ex_comm ..).trans_le (A.ex_le_const_support fun d hd => ?_)
  change (μ.cond E).pr (fun i => win (f i) d) ≤ _
  rw [Law.pr_cond positive]
  refine div_le_div_of_nonneg_right (le_trans ?_ (joint d hd)) positive.le
  rw [Law.pr_map]
  exact μ.pr_mono fun i h => ⟨h.2, budget i h.1 d hd h.2⟩

/-- Quantum success is a nonnegative function of the fixed input.
There is no cost hypothesis on i because the schedule is fixed. -/
theorem fixed (positive : 0 < μ.pr E) {s : X → ℝ}
    (nonneg : ∀ x, 0 ≤ s x) (bound : (μ.map f).ex s ≤ u) :
    ((μ.cond E).map f).ex s ≤ u / μ.pr E := by
  classical
  rw [Law.ex_map, Law.ex_cond positive]
  apply div_le_div_of_nonneg_right _ positive.le
  exact le_trans (μ.ex_mono fun i => by split <;> simp [nonneg]) bound

/-- Recover the slack discarded by the final simplification of
Parameters.error_le. This uses the original parameters and error. -/
theorem reserve {n Q : ℕ} (c : Parameters n) {g : ℝ}
    (dimension : n ≤ (2 : ℝ) ^ g) (queries : Q ≤ (2 : ℝ) ^ g)
    (witnesses : 36 * g ≤ c.h) : (2 * Q + 1) ^ 2 * c.error ≤ exp (-(2*g)) / n := by
  have room : 4 * 16 ^ c.L ≤ n :=
    le_trans (Nat.mul_le_mul_right _ (by linarith [Nat.mul_pos c.P_pos c.h_pos])) c.fits
  have levels : c.L < 16 ^ c.L := Nat.lt_pow_self (by norm_num)
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hL : (c.L + 1 : ℝ) ≤ n := by exact_mod_cast (by omega : c.L + 1 ≤ n)
  have hg : 0 ≤ g := (rpow_le_rpow_left_iff one_lt_two).1 (by rw [rpow_zero]; linarith)
  have two : (2 : ℝ) ^ g ≤ exp g := exp_one_rpow g ▸ rpow_le_rpow zero_le_two (by linarith [add_one_le_exp 1]) hg
  have hQ : 2 * Q + 1 ≤ exp g ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hn.trans (dimension.trans two)) (exp_pos g).le
    linarith
  rw [le_div_iff₀ (by linarith), Parameters.error]
  calc _ ≤ (exp g ^ 2) ^ 2 * (exp g * exp g * exp (-(9 * g))) * exp g := by gcongr <;> linarith
       _ = exp (-(2*g)) := by simp only [sq, ← exp_add]; exact congrArg exp (by ring)

/-- With this slack even an event of mass 1/n² is enough. -/
theorem after_condition {n Q : ℕ} (c : Parameters n) {g : ℝ}
    (dimension : n ≤ (2 : ℝ) ^ g) (queries : Q ≤ (2 : ℝ) ^ g)
    (witnesses : 36 * g ≤ c.h) {p : ℝ} (mass : 1 / (n : ℝ)^2 ≤ p) :
    (2 * Q + 1) ^ 2 * c.error / p ≤ 1 / n := by
  have hn : 0 < n := lt_of_lt_of_le (by have := c.h_pos; have := c.P_pos; positivity) c.fits
  have hg : 0 ≤ g := (rpow_le_rpow_left_iff one_lt_two).1
    (by rw [rpow_zero]; exact (Nat.one_le_cast.mpr hn).trans dimension)
  have two : (2 : ℝ) ^ g ≤ exp g :=
    exp_one_rpow g ▸ rpow_le_rpow zero_le_two (by linarith [add_one_le_exp 1]) hg
  have hsmall : exp (-(2*g)) ≤ p := by
    rw [exp_neg, two_mul, exp_add, ← sq, ← one_div]
    exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
      (Nat.cast_nonneg _) (dimension.trans two) 2)) mass
  have hp := (exp_pos _).trans_le hsmall
  rw [div_le_iff₀ hp, div_mul_eq_mul_div, one_mul]
  exact le_trans (reserve c dimension queries witnesses)
    (div_le_div_of_nonneg_right hsmall (Nat.cast_nonneg _))

#print axioms promised
#print axioms fixed
#print axioms reserve
#print axioms after_condition
end UniqueSink.Audit
