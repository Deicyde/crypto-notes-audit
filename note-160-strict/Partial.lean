import StrictBound

/-!
# A running time guarantee only on the reduction's image

The second stage of a composition needs to run only on outputs of
the first. This permits completely partial solvers outside the promise.
-/

namespace SizeDepth.Strict
open Complexity Shared GuessedPacking GuessedPacking.Domain
open Classical

/-- This version of InTime.preimage_mem_DTIME does not require a total
language decider for the intermediate strings. -/
theorem after_image {L : Lang} {S : ℕ → ℕ} {f : TapeWord → TapeWord} {a c s : ℝ}
    (hf : InTime (fun x => x) f fun x => power c x.length)
    (short : ∀ x, (f x).length ≤ S x.length) (hS : ExponentAtMost S s) (hs : 0 ≤ s)
    (onImage : InTime f (fun x => [decide (x ∈ L)]) fun x => power a (f x).length)
    (ha : 0 < a) (lt : a * s < c) : L ∈ DTIME (power c) :=
  (hf.comp onImage).mono <| BigO.rfl.add <|
    (((hS.ceil_rpow hs ha).bigO lt).comp List.length).mono_left fun x =>
      Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (short x)) ha.le)

theorem partial_errors {Good : TapeWord → Prop} (fixed : FixedReductions Good)
    {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3) (P : TuringMachine) (C : ℕ) :
    ∃ x : TapeWord, Good x ∧
      ¬ P.Outputs x [decide (x ∈ QBF)] (C * power (4 / 3 - ε) x.length + C) := by
  by_contra no
  refine (alternating_linear_time (ε / 2) (by linarith) (by linarith)).2 fun L hL => ?_
  have elevated : L ∈ ATIME (power (1 + ε / 8)) :=
    ATIME_subset_of_bigO (.of_le (le_power (by linarith))) hL
  obtain ⟨f,_,promised,reduction,_,prints⟩ :=
    fixed (1 + ε / 8) (1 + ε / 4) (by linarith) (by linarith) L elevated
  obtain ⟨c,short⟩ := prints.bigO_length
  have solved : InTime f (fun x => [decide (x ∈ L)]) fun x =>
      power (4 / 3 - ε) (f x).length := by
    refine ⟨P,C,fun x => ?_⟩
    have out : P.Outputs (f x) [decide (f x ∈ QBF)] (C * power (4 / 3 - ε) (f x).length + C) :=
      Classical.byContradiction (fun bad => no ⟨f x,promised x,bad⟩)
    simpa only [reduction x] using out
  exact after_image (prints.mono (.of_le fun _ => power_le_power (by linarith) (by linarith) _))
    (S := fun n => c * power (1 + ε / 4) n + c) short
    (((exponentAtMost_power (by linarith)).const_mul c).add_const (by linarith) c) (by linarith)
    solved (by linarith) (by nlinarith)

#print axioms after_image
#print axioms partial_errors
end SizeDepth.Strict
