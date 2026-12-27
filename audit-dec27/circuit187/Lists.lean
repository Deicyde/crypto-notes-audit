import AverageThreeSum.Statements
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb
import Cutoff

/-!
# The full circuit clause of Theorem 5.3 has a common cutoff

The public statement is used as a premise. No result from the proof of
the theorem is imported. For both Sums and Xors we keep the original
parameters, including the exact worst-case exponent and success threshold.

A single instance of Reduces can be vacuous when the wires do not fit.
We apply the quantified theorem at a slightly larger exponent, using its
strict slack. For search with a target the output length is an arbitrary
function. Replace it by zero only where the original wires cannot fit.
This gives a feasible family and preserves every eligible local circuit.
-/

noncomputable section
namespace AverageThreeSum.Audit
open Filter

section
variable {Γ : ℕ → Type} [∀ n, Written (Γ n)] {ρ : ℝ} {P : ℕ → ℕ}

/-- Space for a list, one target and an optional triple. -/
def ShortLists (Γ : ℕ → Type) [∀ n, Written (Γ n)] : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ n : ℕ in atTop,
    n * Written.length (Γ n) + Written.length (Γ n) + (1 + 3 * (n - 1).size) ≤ ⌊(n : ℝ) ^ a⌋₊

theorem short_of_order (order : OrderBetween 3 ρ P)
    (width : ∀ n, Written.length (Γ n) ≤ Nat.log 2 (P n) + 1) : ShortLists Γ := by
  obtain ⟨k,hk⟩ := exists_nat_gt ρ
  intro a ha
  have room : ∀ᶠ n : ℕ in atTop,
      ((n * ((k + 1) * (Nat.log 2 n + 1)) + (k + 1) * (Nat.log 2 n + 1) +
        (1 + 3 * (Nat.log 2 n + 1)) : ℕ) : ℝ) ≤ (n : ℝ) ^ a := by growth
  filter_upwards [order.upper (k - ρ) (sub_pos.mpr hk),room] with n large budget
  rw [show ρ + ((k : ℝ) - ρ) = k by ring, Real.rpow_natCast] at large
  have poly : P n ≤ n ^ k := by exact_mod_cast large
  have bits : Written.length (Γ n) ≤ (k + 1) * (Nat.log 2 n + 1) := by
    have logs := (Nat.log_mono_right (b := 2) poly).trans
      (Nat.log_pow_le (by decide : 1 < 2) n k)
    rw [Nat.succ_mul]
    exact (width n).trans (Nat.add_le_add logs (by omega))
  have index : (n - 1).size ≤ Nat.log 2 n + 1 :=
    (Nat.size_le_size (Nat.sub_le n 1)).trans
      (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left n bits) bits)
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 3 index))).trans (Nat.le_floor budget)

end

section
variable {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)] [∀ n, Finite (Γ n)] [∀ n, Written (Γ n)]
  {Q R : ℕ → Problem} {ρ ϑ a : ℝ}

/-- All five problem variants have matching families at the enlarged budget.
Only search with a target might need a different family. -/
theorem matching_list_family (short : ShortLists Γ) (task : IsListProblem Γ R)
    (big : 1 < a) (le : ϑ ≤ a) :
    ∃ R' : ℕ → Problem, IsListProblem Γ R' ∧ Fits R' a ∧ Nonempty (∀ n, (R' n).Output) ∧
      ∀ n, Written.length (R n).Input + Written.length (R n).Output ≤ ⌊(n : ℝ) ^ ϑ⌋₊ →
        R' n = R n := by
  classical
  have room := short a big
  cases task with
  | searchWithTarget length =>
    let F (n l : ℕ) := searchWithTarget (tripleSum (Γ n) n) l
    let allowed (n : ℕ) :=
      Written.length (F n (length n)).Input + Written.length (F n (length n)).Output ≤
        ⌊(n : ℝ) ^ ϑ⌋₊
    let cap (n : ℕ) := if allowed n then length n else 0
    have kept (n : ℕ) (ok : allowed n) : cap n = length n := by simp [cap,ok]
    refine ⟨fun n => F n (cap n),.searchWithTarget cap,?_,⟨fun _ _ => none⟩,
      fun n ok => congrArg (F n) (kept n ok)⟩
    refine (room.and (eventually_ge_atTop 1)).mono fun n ⟨budget,one⟩ => ?_
    change Written.length (F n (cap n)).Input + Written.length (F n (cap n)).Output ≤ _
    by_cases ok : allowed n
    · rw [kept n ok]
      exact le_trans ok (Nat.floor_le_floor
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr one) le))
    · rw [show cap n = 0 by simp [cap,ok]]
      change n * Written.length (Γ n) + Written.length (Γ n) + 0 * (1 + 3 * (n - 1).size) ≤ _
      rw [Nat.zero_mul,Nat.add_zero]
      exact (Nat.le_add_right _ _).trans budget
  | decisionWithTarget =>
    refine ⟨_,.decisionWithTarget,?_,⟨fun _ => false⟩,fun _ _ => rfl⟩
    exact room.mono fun _ h => (Nat.add_le_add le_rfl (Nat.le_add_right _ _)).trans h
  | plantedDecision three =>
    refine ⟨_,.plantedDecision three,?_,⟨fun _ => false⟩,fun _ _ => rfl⟩
    exact room.mono fun _ h =>
      (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans h
  | search =>
    refine ⟨_,.search,?_,⟨fun _ => none⟩,fun _ _ => rfl⟩
    exact room.mono fun _ h => (Nat.add_le_add (Nat.le_add_right _ _) le_rfl).trans h
  | plantedRecovery =>
    refine ⟨_,.plantedRecovery,?_,⟨fun _ => none⟩,fun _ _ => rfl⟩
    exact room.mono fun _ h => (Nat.add_le_add (Nat.le_add_right _ _) le_rfl).trans h

/-- The parameters and bound of ReducesToLists.reduces, with Common
in place of Reduces at circuit cost. -/
def CommonLists (Γ : ℕ → Type) [∀ n, AddCommGroup (Γ n)] [∀ n, Finite (Γ n)]
    [∀ n, Written (Γ n)] (Q : ℕ → Problem) (ρ : ℝ) : Prop :=
  ∀ (R : ℕ → Problem) (ϑ x τ : ℝ) (ι : ℚ), IsListProblem Γ R → 1 ≤ ϑ → 0 ≤ x →
    0 < ι → 2 * max 1 (ι * ρ) - ι * (2 - ϑ - 2 * x) / 2 < τ → Common Q τ R ϑ x ι

theorem lists_common (h : ReducesToLists Γ Q ρ) (short : ShortLists Γ) :
    CommonLists Γ Q ρ := by
  intro R ϑ x τ ι task linear nonneg pos lt
  obtain ⟨δ,positive,room⟩ := exists_pos_mul_lt (sub_pos.mpr lt) ((ι : ℝ) / 2)
  have newBound : 2 * max 1 (ι * ρ) - ι * (2 - (ϑ + δ) - 2 * x) / 2 < τ := by
    linarith only [room]
  obtain ⟨R',task',fits,⟨out⟩,agree⟩ := matching_list_family short task
    (show 1 < ϑ + δ by linarith) (le_add_of_nonneg_right positive.le)
  exact common_of_matching (h.reduces .size R' (ϑ + δ) x τ ι task' (by linarith) nonneg pos newBound)
    fits out (by exact_mod_cast pos) (le_add_of_nonneg_right positive.le)
    (Filter.Eventually.of_forall agree)

/-- The cutoff precedes both a local capacity and a local algorithm. -/
def CommonForAllLengths (Q : ℕ → Problem) (τ : ℝ) (T : ℕ → ℕ → Problem) (ϑ x ι : ℝ) : Prop :=
  ∃ B : Algorithm Q, Cost.AtMost .size B τ ∧
    ∀ᶠ N : ℕ in atTop,
      let n := ⌊(N : ℝ) ^ ι⌋₊
      ∀ (l : ℕ) (A : (T n l).Input → Law (T n l).Output),
        Local (T n l) ⌊(n : ℝ) ^ ϑ⌋₊ A →
        (n : ℝ) ^ (-x) ≤ (T n l).success A → 1 - 1 / (N : ℝ) ^ 5 ≤ (Q N).success (B N)

/-- The family of capacities used in the proof need not be computable. -/
theorem common_for_all_lengths {T : ℕ → ℕ → Problem} {τ x ι : ℝ}
    (h : ∀ length : ℕ → ℕ, Common Q τ (fun n => T n (length n)) ϑ x ι) :
    CommonForAllLengths Q τ T ϑ x ι := by
  classical
  let Good (n l : ℕ) : Prop :=
    ∃ A : (T n l).Input → Law (T n l).Output,
      Local (T n l) ⌊(n : ℝ) ^ ϑ⌋₊ A ∧ (n : ℝ) ^ (-x) ≤ (T n l).success A
  let length (n : ℕ) := if p : ∃ l, Good n l then Classical.choose p else 0
  have chosen (n : ℕ) (p : ∃ l, Good n l) : Good n (length n) := by
    dsimp only [length]
    rw [dif_pos p]
    exact Classical.choose_spec p
  obtain ⟨B,cheap,transfers⟩ := h length
  refine ⟨B,cheap,transfers.mono fun N ok => ?_⟩
  dsimp only
  intro l A cost success
  obtain ⟨A',cost',success'⟩ := chosen ⌊(N : ℝ) ^ ι⌋₊ ⟨l,A,cost,success⟩
  exact ok A' cost' success'

/-- For target search a single cutoff and answer family work for every
local output capacity at once, at the original exponents and error bound. -/
theorem all_capacities (h : CommonLists Γ Q ρ) (ϑ x τ : ℝ) (ι : ℚ)
    (linear : 1 ≤ ϑ) (nonneg : 0 ≤ x) (pos : 0 < ι)
    (lt : 2 * max 1 (ι * ρ) - ι * (2 - ϑ - 2 * x) / 2 < τ) :
    CommonForAllLengths Q τ (fun n l => searchWithTarget (tripleSum (Γ n) n) l) ϑ x ι :=
  common_for_all_lengths fun length =>
    h _ ϑ x τ ι (.searchWithTarget length) linear nonneg pos lt

end

/-- Theorem 5.3(b), all modular list tasks, using just its stated hypotheses. -/
theorem sums_common (h : Sums) (ρ : ℝ) (P : ℕ → ℕ) [∀ n, NeZero (P n)]
    (three : 3 ≤ ρ) (order : OrderBetween 3 ρ P) :
    ∀ Q ∈ [threeSum, threeListSum], ∀ c, CommonLists (fun n => ZMod (P n)) (Q c) ρ := by
  intro Q mem c
  refine lists_common (h ρ P three order Q mem c) (short_of_order order fun n => ?_)
  exact (Nat.size_le_size (Nat.sub_le (P n) 1)).trans
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (P n)))

/-- Theorem 5.3(a), all binary-vector list tasks, again without extra assumptions. -/
theorem xors_common (h : Xors) (ρ : ℝ) (m : ℕ → ℕ)
    (three : 3 ≤ ρ) (order : OrderBetween 3 ρ (fun n => 2 ^ m n)) :
    ∀ Q ∈ [threeXor, threeListXor], ∀ c,
      CommonLists (fun n => Fin (m n) → ZMod 2) (Q c) ρ := by
  intro Q mem c
  refine lists_common (h ρ m three order Q mem c) (short_of_order order fun n => ?_)
  change m n * 1 ≤ Nat.log 2 (2 ^ m n) + 1
  rw [Nat.mul_one,Nat.log_pow (by decide : 1 < 2)]
  exact Nat.le_succ _

#print axioms short_of_order
#print axioms matching_list_family
#print axioms lists_common
#print axioms common_for_all_lengths
#print axioms all_capacities
#print axioms sums_common
#print axioms xors_common
end AverageThreeSum.Audit
