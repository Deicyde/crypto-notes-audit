import DomainStage
import PaddedFormat
import TimedPad

/-!
Preserve the closed image of note 160's reduction. Construct an easy upper
bound on the output length, leaving strict exponent slack for timed padding.
-/

namespace SizeDepth.GuessedPacking.Domain
open Complexity Shared

/-- Keep the formula witnesses visible through the exponent change in
SizeDepth/LowerBound/Reduction.lean, lines 57–67. -/
theorem closed_reduction {Y : Lang} {a d : ℝ} (hY : Y ∈ ATIME (power a))
    (ha : 1 ≤ a) (ad : a < d) :
    ∃ Φ : TapeWord → QuantifiedFormula,
      (∀ x, (Φ x).IsClosed ∧ (encode (Φ x) ∈ QBF ↔ x ∈ Y)) ∧
      InTime (fun x => x) (fun x => encode (Φ x)) fun x => power d x.length := by
  obtain ⟨c, ac, cd⟩ := exists_between ad
  obtain ⟨T, quick, above, below⟩ := exists_between_powers (by linarith) ac
  have major (n) : power a n ≤ T n := (Nat.le_add_right ..).trans (above n)
  have long (n) : n ≤ T n := (le_power ha n).trans (major n)
  obtain ⟨Φ, k, reduces, prints⟩ :=
    reduces_to_qbf (ATIME_subset_of_bigO (.of_le major) hY) (constructibleIn_of_btime quick long) long
  exact ⟨Φ, reduces, prints.mono (((below.mul_small (below.log.pow_small k)).bigO_power cd).comp List.length)⟩

/-- Bounds hold at every n, including zero. The binary algorithm for B follows
from the between-powers construction, even when d and p are arbitrary reals. -/
theorem padding_schedule {f : TapeWord → TapeWord} {d p : ℝ}
    (hf : InTime (fun x => x) f fun x => power d x.length) (hd : 1 ≤ d) (dp : d < p) :
    ∃ B : ℕ → ℕ, (BTime enc fun n : Binary ℕ => B n.val) ∧
      (∀ x, (f x).length ≤ B x.length) ∧ (∀ n, n + 2 ≤ B n) ∧ ExponentAtMost B p := by
  obtain ⟨C, length⟩ := hf.bigO_length
  obtain ⟨T, quick, above, below⟩ := exists_between_powers (zero_le_one.trans hd) dp
  refine ⟨fun n => (C + 1) * T n + C, ((BTime.const (C + 1)).mulNat quick).addNat (.const C),
    ?_, ?_, (below.const_mul (C + 1)).add_const (zero_le_one.trans (hd.trans dp.le)) C⟩
  · intro x
    have ht : power d x.length ≤ T x.length := (Nat.le_add_right ..).trans (above _)
    exact (length x).trans (Nat.add_le_add_right (Nat.mul_le_mul C.le_succ ht) C)
  · intro n
    have ht : n + 2 ≤ T n := (Nat.add_le_add_right (le_power hd n) 2).trans (above n)
    exact ht.trans ((Nat.le_mul_of_pos_left _ C.succ_pos).trans (Nat.le_add_right ..))

/-- B is an input-length schedule. Multiplying it by a fixed constant
allows an arbitrarily long common prefix across all inputs of each length. -/
theorem fixed_padded (N : ℕ) : FixedReductions (PaddedImage N) := by
  intro a b ha ab Y hY
  obtain ⟨p, ap, pb⟩ := exists_between ab
  obtain ⟨d, ad, dp⟩ := exists_between ap
  obtain ⟨Φ, reduces, prints⟩ := closed_reduction hY ha.le ad
  have hd := ha.trans ad
  obtain ⟨B, easy, bound, _, size⟩ := padding_schedule prints hd.le dp
  have fast : InTime (fun x => x) (fun x => encode (Φ x)) fun x => power p x.length :=
    prints.mono (.of_le fun x => power_le_power (zero_lt_one.trans hd) dp.le x.length)
  let A (n : ℕ) := 16*(N+1)*(B n+1)
  have easyA : BTime enc fun n : Binary ℕ => A n.val :=
    (BTime.const (16*(N+1))).mulNat (easy.addNat (.const 1))
  have sizeA : ExponentAtMost A p :=
    (size.add_const (zero_lt_one.trans (ha.trans ap)).le 1).const_mul (16*(N+1))
  have room (x : TapeWord) : 16*(N+1)*((encode (Φ x)).length+1) ≤ A x.length :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (bound x) 1)
  let Ψ (x : TapeWord) := FreshPad.pad (Φ x) (A x.length)
  have info (x : TapeWord) :=
    FreshPad.exact_padding (Φ x) (reduces x).1 (A x.length) (bound_original (room x))
  have quick : InTime (fun x => x) (fun x => encode (Ψ x)) fun x => power b x.length :=
    (timed_bits (ha.trans ap).le pb fast easyA sizeA).congr fun x => FreshPad.encode_pad (Φ x) (A x.length)
  exact ⟨fun x => encode (Ψ x), fun n => 4 * A n + 11,
    fun x => ⟨Φ x,A x.length,(reduces x).1,room x,rfl⟩,
    fun x => (info x).2.2.trans (reduces x).2,
    fun x => (info x).2.1, quick⟩

/-- The program may behave arbitrarily even on closed formulas outside
the specified image. Both layout functions can be uncomputable. -/
theorem not_decides_padded {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (N : ℕ) (pos : 0 < ε) (small : ε < 1 / 3)
    (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) :
    ¬ DecidesOn (PaddedImage N) R w k (power (4 / 3 - ε)) :=
  not_decides_of_fixed (fixed_padded N) pos small hR fits short

/-- For every proposed time constant and every required input length there
is an error on a padded closed formula at some time at or after the deadline. -/
theorem arbitrarily_long_error {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (pos : 0 < ε) (small : ε < 1 / 3)
    (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) (N C : ℕ) :
    ∃ x : TapeWord, PaddedImage N x ∧ ClosedInput x ∧ N ≤ x.length ∧
      (∃ tail, x = commonPrefix N x.length ++ tail ∧ 4*(N+1)*tail.length < x.length) ∧
      ∃ t ≥ C * power (4 / 3 - ε) x.length + C,
        ¬ ((R.run (w x.length) (k x.length) x t).1.val.val % 2 = 1 ↔ x ∈ QBF) := by
  by_contra absent
  apply not_decides_padded N pos small hR fits short
  refine ⟨C, fun x h t late => ?_⟩
  obtain ⟨large,pref⟩ := h.long_prefix
  exact Classical.byContradiction fun wrong => absent ⟨x,h,h.closed,large,pref,t,late,wrong⟩

theorem not_decides_closed {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (pos : 0 < ε) (small : ε < 1 / 3)
    (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) :
    ¬ DecidesOn ClosedInput R w k (power (4 / 3 - ε)) := by
  rintro ⟨C,h⟩
  exact not_decides_padded 0 pos small hR fits short ⟨C,fun x hx => h x hx.closed⟩

/-- The original total guarantee, even with an arbitrary choice of language
outside the promise, always implies the new hypothesis. -/
theorem of_decides {R : RAM} {w k T : ℕ → ℕ} {L : Lang}
    (same : AgreesWithQBF L) (h : R.Decides w k L T) : DecidesOn ClosedInput R w k T := by
  obtain ⟨C, good⟩ := h
  refine ⟨C, ?_⟩
  rintro _ ⟨Φ,closed,rfl⟩ t late
  exact (good _ t late).trans (same Φ closed)

#print axioms closed_reduction
#print axioms padding_schedule
#print axioms fixed_padded
#print axioms not_decides_padded
#print axioms arbitrarily_long_error
#print axioms not_decides_closed
#print axioms of_decides
end SizeDepth.GuessedPacking.Domain

namespace SizeDepth.GuessedPacking.Pair
open Complexity Shared

/-- In particular the original total guarantee is impossible too. -/
theorem not_decides_with_arbitrary_layout {L : Lang} {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (hL : AgreesWithQBF L) (pos : 0 < ε) (small : ε < 1 / 3)
    (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) :
    ¬ R.Decides w k L (power (4 / 3 - ε)) :=
  fun h => Domain.not_decides_closed pos small hR fits short (Domain.of_decides hL h)

#print axioms not_decides_with_arbitrary_layout
end SizeDepth.GuessedPacking.Pair
