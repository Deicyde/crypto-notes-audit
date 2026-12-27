import AverageThreeSum.Statements
import Mixtures

/-!
Two changes to note 187, Theorem 1.1. First allow arbitrary mixtures
of affordable components on the average-case side. Then score the
same algorithms only on solvable inputs. The budget still applies
to all inputs. Neither proof imports a reduction or assumes Main.
-/

noncomputable section
namespace AverageThreeSum.Audit
open Filter

theorem random_mixture_iff (a : ℝ) (p : ℕ → ℝ) :
    MixtureSolver randomThreeSum a p ↔ HasSolver .size randomThreeSum a p :=
  solver_iff (R := randomThreeSum) (fun n => search_affine (integerSum (n ^ 3) n))
    (fun _ => none) a p

def MixedPremise (cost : Cost) (a : ℝ) (p : ℕ → ℝ) : Prop :=
  match cost with
  | .time => HasSolver .time randomThreeSum a p
  | .size => MixtureSolver randomThreeSum a p

theorem mixed_iff (cost : Cost) (a : ℝ) (p : ℕ → ℝ) :
    MixedPremise cost a p ↔ HasSolver cost randomThreeSum a p := by
  cases cost with
  | time => exact Iff.rfl
  | size => exact random_mixture_iff a p

/-- A task with exactly the same representations. Only the input law in
its success functional is changed. -/
abbrev onSolvable (n : ℕ) : Problem where
  Input := Fin n → Bounded (n ^ 3)
  Output := Option (Triple n)
  success A := findsSolution (integerSum (n ^ 3) n)
    ((unif (Fin n → Bounded (n ^ 3))).cond fun h => ∃ I, integerSum (n ^ 3) n h I = 0) A

def mass (n : ℕ) : ℝ :=
  (unif (Fin n → Bounded (n ^ 3))).pr fun h => ∃ I, integerSum (n ^ 3) n h I = 0

theorem rescale (n : ℕ) (A : (randomThreeSum n).Input → Law (randomThreeSum n).Output) :
    (randomThreeSum n).success A = mass n * (onSolvable n).success A :=
  search_condition (integerSum (n ^ 3) n) (unif _) A

theorem conditional_to_uniform (prob : OneInSixteen) {cost : Cost} {a p : ℝ}
    (hp : 0 < p) (h : HasSolver cost onSolvable a (fun _ => p)) :
    HasSolver cost randomThreeSum a (fun _ => p / 17) := by
  obtain ⟨A,cheap,good⟩ := h
  refine ⟨A,cheap,?_⟩
  filter_upwards [prob,good] with n hm hn
  have lower : 1 / 17 ≤ mass n := hm.1
  calc
    p / 17 = (1 / 17 : ℝ) * p := by ring
    _ ≤ mass n * (onSolvable n).success (A n) :=
      mul_le_mul lower hn hp.le (by linarith)
    _ = _ := (rescale n (A n)).symm

theorem uniform_to_conditional (prob : OneInSixteen) {cost : Cost} {a p : ℝ}
    (hp : 0 < p) (h : HasSolver cost randomThreeSum a (fun _ => p)) :
    HasSolver cost onSolvable a (fun _ => 16 * p) := by
  obtain ⟨A,cheap,good⟩ := h
  refine ⟨A,cheap,?_⟩
  filter_upwards [prob,good] with n hm hn
  have lower : 1 / 17 ≤ mass n := hm.1
  have upper : mass n ≤ 1 / 16 := hm.2
  have scaled : p ≤ mass n * (onSolvable n).success (A n) :=
    le_trans hn (rescale n (A n)).le
  change 16 * p ≤ (onSolvable n).success (A n)
  have positive : 0 < (onSolvable n).success (A n) :=
    pos_of_mul_pos_right (hp.trans_le scaled) (by linarith : 0 ≤ mass n)
  linarith [mul_le_mul_of_nonneg_right upper positive.le]

/-- Equality of the whole sets of affordable exponents, prior to
taking an infimum. No need for either infimum to be attained. -/
theorem same_exponents (prob : OneInSixteen) (cost : Cost) :
    {a : ℝ | ∃ p > (0 : ℝ), MixedPremise cost a fun _ => p} =
    {a : ℝ | ∃ p > (0 : ℝ), HasSolver cost onSolvable a fun _ => p} := by
  ext a
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨16 * p,by positivity,uniform_to_conditional prob hp ((mixed_iff _ _ _).mp h)⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p / 17,by positivity,(mixed_iff _ _ _).mpr (conditional_to_uniform prob hp h)⟩

def WithPremise (H : Cost → ℝ → (ℕ → ℝ) → Prop) : Prop :=
  ∀ (cost : Cost) (ε p : ℝ), 0 < ε → ε ≤ 1 → 0 < p → H cost (2 - ε) (fun _ => p) →
    ∀ ε' < ε / 6, ∀ c, Solvable cost (threeSum c) (2 - ε')

theorem main_mixed : Main ↔ WithPremise MixedPremise := by
  constructor
  · intro main cost ε p hε le hp h
    exact main cost ε p hε le hp ((mixed_iff _ _ _).mp h)
  · intro main cost ε p hε le hp h
    exact main cost ε p hε le hp ((mixed_iff _ _ _).mpr h)

theorem main_conditional (prob : OneInSixteen) :
    Main ↔ WithPremise (fun cost => HasSolver cost onSolvable) := by
  constructor
  · intro main cost ε p hε le hp h
    exact main cost ε (p / 17) hε le (by positivity) (conditional_to_uniform prob hp h)
  · intro main cost ε p hε le hp h
    exact main cost ε (16 * p) hε le (by positivity) (uniform_to_conditional prob hp h)

/-- A solver and its constant success probability may even depend on
the slack allowed in the average-case exponent. No change to ε'/ε. -/
def WithSlack : Prop :=
  ∀ (cost : Cost) (ε : ℝ), 0 < ε → ε ≤ 1 →
    (∀ δ > (0 : ℝ), ∃ p > (0 : ℝ), MixedPremise cost (2 - ε + δ) (fun _ => p)) →
    ∀ ε' < ε / 6, ∀ c, Solvable cost (threeSum c) (2 - ε')

theorem main_with_slack (main : Main) : WithSlack := by
  intro cost ε pos le sol ε' lt
  obtain ⟨δ,small,room⟩ := exists_between (show 0 < min ε (ε - 6 * ε') by
    exact lt_min pos (by linarith))
  obtain ⟨p,hp,h⟩ := sol δ small
  rw [show 2 - ε + δ = 2 - (ε - δ) by ring] at h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp room
  exact main_mixed.mp main cost (ε - δ) p (by linarith) (by linarith) hp h ε' (by linarith)

#print axioms random_mixture_iff
#print axioms mixed_iff
#print axioms rescale
#print axioms conditional_to_uniform
#print axioms uniform_to_conditional
#print axioms same_exponents
#print axioms main_mixed
#print axioms main_conditional
#print axioms main_with_slack
end AverageThreeSum.Audit
