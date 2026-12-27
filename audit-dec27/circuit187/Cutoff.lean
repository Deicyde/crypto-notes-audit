import AverageThreeSum.Definitions.Algorithms
import Shared.Probability.Uniform

/-!
# One cutoff for locally affordable circuits in note 187

The original circuit cost permits an unrelated circuit at each length.
Select a solver meeting the requested probability wherever one exists,
using a fallback at the other lengths. One application of the original
reduction now supplies a single worst-case family and a single cutoff.
There is no algorithm here for making the selection or sampling a circuit.
-/

noncomputable section
namespace AverageThreeSum.Audit
open Complexity Cryptography Filter

/-- The exact per-length cost inside the circuit branch of Cost.AtMost. -/
def Local (P : Problem) (s : ℕ) (a : P.Input → Law P.Output) : Prop :=
  Written.length P.Input + Written.length P.Output ≤ s ∧
    ∃ circuit, HasRandomCirc circuit s ∧ ∀ x, circuit (wires x) = (a x).map wires

def Fits (R : ℕ → Problem) (ϑ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Written.length (R n).Input + Written.length (R n).Output ≤ ⌊(n : ℝ) ^ ϑ⌋₊

variable {Q R : ℕ → Problem} {τ ϑ x ι : ℝ}

theorem atMost_iff (A : Algorithm R) (ϑ : ℝ) :
    Cost.AtMost .size A ϑ ↔ ∀ᶠ n : ℕ in atTop, Local (R n) ⌊(n : ℝ) ^ ϑ⌋₊ (A n) := Iff.rfl

/-- Constant-output circuits need no gates or random bits. -/
theorem constant_local (P : Problem) (s : ℕ) (y : P.Output)
    (fits : Written.length P.Input + Written.length P.Output ≤ s) :
    Local P s (fun _ => Law.pure y) := by
  refine ⟨fits,fun _ => Law.pure (wires y),?_,fun _ => rfl⟩
  refine ⟨0,Nat.zero_le _,fun _ => wires y,?_,fun _ => (law_const _).symm⟩
  exact ⟨0,Nat.zero_le _,_,.start,fun j => Or.inr ⟨bit j (wires y),rfl⟩⟩

/-- When the output type has a default at all lengths, the only way for
all input families to be over budget is for the wires themselves not to fit. -/
theorem feasible_iff (out : ∀ n, (R n).Output) :
    (∃ A : Algorithm R, Cost.AtMost .size A ϑ) ↔ Fits R ϑ := by
  constructor
  · rintro ⟨A,cheap⟩
    exact ((atMost_iff A ϑ).mp cheap).mono fun _ h => h.1
  · intro fits
    refine ⟨fun n _ => Law.pure (out n),?_⟩
    exact Filter.Eventually.mono fits fun n fit => constant_local _ _ (out n) fit

/-- A single family B, with a single large-length cutoff *before* the
quantifier over local algorithms, at the same exponents and error bound. -/
def Common (Q : ℕ → Problem) (τ : ℝ) (R : ℕ → Problem) (ϑ x ι : ℝ) : Prop :=
  ∃ B : Algorithm Q, Cost.AtMost .size B τ ∧
    ∀ᶠ N : ℕ in atTop,
      let n := ⌊(N : ℝ) ^ ι⌋₊
      ∀ a : (R n).Input → Law (R n).Output,
        Local (R n) ⌊(n : ℝ) ^ ϑ⌋₊ a →
        (n : ℝ) ^ (-x) ≤ (R n).success a → 1 - 1 / (N : ℝ) ^ 5 ≤ (Q N).success (B N)

/-- Choice is made independently at each size, before applying Reduces. -/
theorem common_of_reduces (h : Reduces .size Q τ R ϑ x ι)
    (feasible : ∃ A : Algorithm R, Cost.AtMost .size A ϑ) :
    Common Q τ R ϑ x ι := by
  classical
  obtain ⟨fallback,cheap⟩ := feasible
  let Good (n : ℕ) (a : (R n).Input → Law (R n).Output) :=
    Local (R n) ⌊(n : ℝ) ^ ϑ⌋₊ a ∧ (n : ℝ) ^ (-x) ≤ (R n).success a
  let A : Algorithm R := fun n =>
    if p : ∃ a, Good n a then Classical.choose p else fallback n
  have why (n : ℕ) (p : ∃ a, Good n a) : Good n (A n) := by
    dsimp only [A]
    rw [dif_pos p]
    exact Classical.choose_spec p
  have within : Cost.AtMost .size A ϑ := by
    apply (atMost_iff A ϑ).mpr
    refine ((atMost_iff fallback ϑ).mp cheap).mono fun n hn => ?_
    by_cases p : ∃ a, Good n a
    · exact (why n p).1
    · dsimp only [A]
      rw [dif_neg p]
      exact hn
  obtain ⟨B,small,transfers⟩ := h A within
  refine ⟨B,small,transfers.mono fun N ok => ?_⟩
  dsimp only
  exact fun a cost success => ok (why _ ⟨a,cost,success⟩).2

theorem reduces_of_common (h : Common Q τ R ϑ x ι) (pos : 0 < ι) :
    Reduces .size Q τ R ϑ x ι := by
  obtain ⟨B,small,transfers⟩ := h
  intro A cheap
  have large : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ ι⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop)
  have costs := large.eventually ((atMost_iff A ϑ).mp cheap)
  exact ⟨B,small,(transfers.and costs).mono fun N pair => pair.1 (A _) pair.2⟩

/-- No default value or wire feasibility is assumed. The implication
in the right side records the genuinely vacuous case. -/
theorem reduces_iff (pos : 0 < ι) :
    Reduces .size Q τ R ϑ x ι ↔
      ((∃ A : Algorithm R, Cost.AtMost .size A ϑ) → Common Q τ R ϑ x ι) :=
  ⟨common_of_reduces,fun h A cheap => reduces_of_common (h ⟨A,cheap⟩) pos A cheap⟩

theorem reduces_iff_fits (out : ∀ n, (R n).Output) (pos : 0 < ι) :
    Reduces .size Q τ R ϑ x ι ↔ (Fits R ϑ → Common Q τ R ϑ x ι) := by
  rw [reduces_iff pos,feasible_iff out]

theorem Local.mono {P : Problem} {s t : ℕ} {a : P.Input → Law P.Output}
    (h : Local P s a) (le : s ≤ t) : Local P t a := by
  obtain ⟨fit,circuit,⟨r,coins,g,⟨d,gates,w,grows,output⟩,same⟩,sim⟩ := h
  exact ⟨fit.trans le,circuit,⟨r,coins.trans le,g,⟨d,gates.trans le,w,grows,output⟩,same⟩,sim⟩

/-- A nearby reduction with room in its budget can recover a statement
even when R itself does not fit at all large lengths. The two tasks need
only agree at large lengths at which R's wires fit its own budget. -/
theorem common_of_matching {R' : ℕ → Problem} {ϑ' : ℝ}
    (h : Reduces .size Q τ R' ϑ' x ι) (fits : Fits R' ϑ') (out : ∀ n, (R' n).Output)
    (pos : 0 < ι) (le : ϑ ≤ ϑ')
    (agree : ∀ᶠ n : ℕ in atTop,
      Written.length (R n).Input + Written.length (R n).Output ≤ ⌊(n : ℝ) ^ ϑ⌋₊ → R' n = R n) :
    Common Q τ R ϑ x ι := by
  obtain ⟨B,small,transfers⟩ := (reduces_iff_fits out pos).mp h fits
  have large : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ ι⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop)
  have matching := large.eventually ((eventually_ge_atTop 1).and agree)
  refine ⟨B,small,(transfers.and matching).mono fun N ⟨good,one,same⟩ => ?_⟩
  dsimp only at good ⊢
  intro a cost success
  rw [same cost.1] at good
  exact good a (cost.mono (Nat.floor_le_floor
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) le))) success

#print axioms atMost_iff
#print axioms constant_local
#print axioms feasible_iff
#print axioms common_of_reduces
#print axioms reduces_of_common
#print axioms reduces_iff
#print axioms reduces_iff_fits
#print axioms Local.mono
#print axioms common_of_matching
end AverageThreeSum.Audit
