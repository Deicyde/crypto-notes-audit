import Thin

/-!
# One hard length for all sufficiently short layouts

The input to this argument is the strengthened QBF lower bound in Thin.
There the width and packing schedules are arbitrary functions of length.
They need not be computable. That freedom is essential here, since the
least successful width on a length slice is chosen by classical logic.

For a fixed uniform processor and a fixed exponent saving, one positive
width exponent works for all time constants and all lower cutoffs. At
each resulting length every fitting layout up to this width fails. The
formula and the time of error may depend on the layout. There is no
claim of a common formula, a mistake at the exact deadline, or a hard
slice at every length. The exponent can depend on the processor.
-/

namespace SizeDepth.GuessedPacking.Domain
open Complexity Shared Filter

/-- If every subpolynomial schedule has arbitrarily late bad slices, then
one positive power already gives a simultaneous obstruction. The auxiliary
parameter k costs nothing to select. Even the width can be chosen separately
at each length, since the only growth condition is an eventual bound. -/
private theorem common_power
    (legal bad : ℕ → ℕ → ℕ → Prop)
    (fallback : ∀ n, ∃ u k, legal n u k)
    (hard : ∀ w k : ℕ → ℕ, (∀ n, legal n (w n) (k n)) → ExponentAtMost w 0 →
      ∀ M : ℕ, ∃ n ≥ M, bad n (w n) (k n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ n ≥ M, ∀ u k : ℕ,
      (u : ℝ) ≤ (n : ℝ) ^ δ → legal n u k → bad n u k := by
  classical
  by_contra fail
  push Not at fail
  obtain ⟨M, after⟩ := fail 1 zero_lt_one
  let P (n u : ℕ) := ∃ k, legal n u k ∧ (M ≤ n → ¬ bad n u k)
  have ex (n : ℕ) : ∃ u, P n u := by
    by_cases hn : M ≤ n
    · obtain ⟨u, k, _, ok, good⟩ := after n hn
      exact ⟨u, k, ok, fun _ => good⟩
    · obtain ⟨u, k, ok⟩ := fallback n
      exact ⟨u, k, ok, fun h => (hn h).elim⟩
  let w (n : ℕ) := Nat.find (ex n)
  have short : ExponentAtMost w 0 := by
    intro δ pos
    simp only [zero_add]
    obtain ⟨L, small⟩ := fail δ pos
    refine eventually_atTop.2 ⟨L, fun n hn => ?_⟩
    obtain ⟨u, k, bound, ok, good⟩ := small n hn
    have least : w n ≤ u := Nat.find_min' (ex n) ⟨k, ok, fun _ => good⟩
    exact (Nat.cast_le.2 least).trans bound
  have spec (n : ℕ) : ∃ k, legal n (w n) k ∧ (M ≤ n → ¬ bad n (w n) k) :=
    Nat.find_spec (ex n)
  choose k hk using spec
  obtain ⟨n, hn, b⟩ := hard w k (fun n => (hk n).1) short M
  exact (hk n).2 hn b

/-- Use the original lower bound with half the exponent saving. Its single
deadline eventually covers each fixed multiplicative and additive constant
at the requested exponent. The width exponent stays independent of C. -/
private theorem deadline_slack {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C * power (4 / 3 - ε) n + C ≤ 1 * power (4 / 3 - ε / 2) n + 1 := by
  have hp : 0 < 4 / 3 - ε := by linarith
  have growth := ((exponentAtMost_power hp).const_mul C).add_const hp.le C
  refine (growth.eventually_le (β := 4 / 3 - ε / 2) (by linarith)).mono fun n bound => ?_
  have le : C * power (4 / 3 - ε) n + C ≤ power (4 / 3 - ε / 2) n :=
    (Nat.cast_le (α := ℝ)).mp (bound.trans (Nat.le_ceil _))
  omega

/-- At one arbitrarily large length every fitting pair of width and packing
up to the same power fails. The displayed ordinary width fits with one bit
per cell, so the universal assertion about layouts is nonvacuous. -/
theorem simultaneous_layouts {R : RAM} {ε : ℝ}
    (pos : 0 < ε) (small : ε < 1 / 3) (hR : R.IsUniform) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C M : ℕ, ∃ n ≥ M,
      ((n.log2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ δ ∧
      ∀ u k : ℕ, (u : ℝ) ≤ (n : ℝ) ^ δ →
        1 ≤ k → k ≤ u → n ≤ k * (2 ^ u - 1) →
        ∃ x : TapeWord, x.length = n ∧ Thin x ∧ ClosedInput x ∧
          ∃ t ≥ C * power (4 / 3 - ε) n + C,
            ¬ ((R.run u k x t).1.val.val % 2 = 1 ↔ x ∈ QBF) := by
  let legal (n u k : ℕ) := 1 ≤ k ∧ k ≤ u ∧ n ≤ k * (2 ^ u - 1)
  let bad (n u k : ℕ) := ∃ x : TapeWord, x.length = n ∧ Thin x ∧ ClosedInput x ∧
    ∃ t ≥ 1 * power (4 / 3 - ε / 2) n + 1,
      ¬ ((R.run u k x t).1.val.val % 2 = 1 ↔ x ∈ QBF)
  have fallback (n : ℕ) : ∃ u k, legal n u k := by
    have room : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    exact ⟨n.log2 + 1, 1, le_rfl, by omega, by omega⟩
  have hard (w k : ℕ → ℕ) (fit : ∀ n, legal n (w n) (k n)) (short : ExponentAtMost w 0)
      (M : ℕ) : ∃ n ≥ M, bad n (w n) (k n) := by
    obtain ⟨x, hx, closed, large, _, t, late, wrong⟩ :=
      thin_errors (half_pos pos) (by linarith) hR (w := w) (k := k) fit short M 1
    exact ⟨x.length, large, x, rfl, hx, closed, t, late, wrong⟩
  obtain ⟨δ, positive, common⟩ := common_power legal bad fallback hard
  refine ⟨δ, positive, fun C M => ?_⟩
  have ordinary : ExponentAtMost (fun n : ℕ => n.log2 + 1) 0 := by
    simpa only [one_mul] using exponentAtMost_logarithm 1
  obtain ⟨L, enough⟩ := eventually_atTop.1
    ((ordinary.eventually_le positive).and (deadline_slack pos small C))
  obtain ⟨n, large, all⟩ := common (max M L)
  obtain ⟨size, time⟩ := enough n (le_trans (le_max_right _ _) large)
  refine ⟨n, le_trans (le_max_left _ _) large, size, fun u k cap hk hu fit => ?_⟩
  obtain ⟨x, len, hx, closed, t, late, wrong⟩ := all u k cap ⟨hk, hu, fit⟩
  exact ⟨x, len, hx, closed, t, time.trans late, wrong⟩

/-- In particular any one subpolynomial width schedule has arbitrarily large
lengths at which *all* its fitting packing choices fail. The hypothesis k₀
only ensures that the set of choices is nonempty at every length. -/
theorem simultaneous_packings {R : RAM} {ε : ℝ} {w k₀ : ℕ → ℕ}
    (pos : 0 < ε) (small : ε < 1 / 3) (hR : R.IsUniform)
    (fits : RAM.InputFits w k₀) (short : ExponentAtMost w 0) (C M : ℕ) :
    ∃ n ≥ M, 1 ≤ k₀ n ∧ k₀ n ≤ w n ∧ n ≤ k₀ n * (2 ^ w n - 1) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ w n → n ≤ k * (2 ^ w n - 1) →
        ∃ x : TapeWord, x.length = n ∧ Thin x ∧ ClosedInput x ∧
          ∃ t ≥ C * power (4 / 3 - ε) n + C,
            ¬ ((R.run (w n) k x t).1.val.val % 2 = 1 ↔ x ∈ QBF) := by
  obtain ⟨δ, positive, common⟩ := simultaneous_layouts pos small hR
  obtain ⟨L, smallWidth⟩ := eventually_atTop.1 (short.eventually_le positive)
  obtain ⟨n, large, _, all⟩ := common C (max M L)
  obtain ⟨one, le, room⟩ := fits n
  exact ⟨n, le_trans (le_max_left _ _) large, one, le, room,
    fun k => all (w n) k (smallWidth n (le_trans (le_max_right _ _) large))⟩

#print axioms simultaneous_layouts
#print axioms simultaneous_packings
end SizeDepth.GuessedPacking.Domain
