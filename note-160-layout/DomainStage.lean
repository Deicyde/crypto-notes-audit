import PairEnd
import DomainTrial

namespace SizeDepth.GuessedPacking.Domain
open Complexity Shared Filter

/-- Every image is promised, with length fixed by the input length. Neither
the schedule nor the layout requires a separate machine in this premise. -/
def FixedReductions (Good : List Bool → Prop) : Prop :=
  ∀ (a q : ℝ), 1 < a → a < q → ∀ Y ∈ ATIME (power a),
    ∃ (f : TapeWord → TapeWord) (N : ℕ → ℕ),
      (∀ x, Good (f x)) ∧ (∀ x, f x ∈ QBF ↔ x ∈ Y) ∧ (∀ x, (f x).length = N x.length) ∧
      InTime (fun x => x) f fun x => power q x.length

theorem small_of_subpolynomial {g : ℕ → ℕ} (hg : ExponentAtMost g 0) : Small g := by
  intro C
  obtain ⟨N, big⟩ := eventually_atTop.1 ((hg.const_mul C).eventually_le (β := 1) zero_lt_one)
  refine ⟨N, fun n hn => (Nat.cast_le (α := ℝ)).mp ?_⟩
  simpa only [Real.rpow_one] using big n hn

theorem small_slot {k w N : ℕ → ℕ} {f : TapeWord → TapeWord} {q : ℝ}
    (short : ExponentAtMost w 0) (fits : RAM.InputFits w k)
    (fixed : ∀ x, (f x).length = N x.length)
    (hf : InTime (fun x => x) f fun x => power q x.length) (hq : 0 < q) :
    Small (fun n => k (N n) + 1) := by
  obtain ⟨C, length⟩ := hf.bigO_length
  have hN : ExponentAtMost N q := by
    refine (((exponentAtMost_power hq).const_mul C).add_const hq.le C).of_le fun n => ?_
    have le := length (List.replicate n false)
    dsimp only at le
    rw [fixed, List.length_replicate] at le
    exact le
  have hk : ExponentAtMost k 0 := short.of_le fun n => (fits n).2.1
  exact small_of_subpolynomial ((hk.comp_small hN).add_const le_rfl 1)

#print axioms small_slot
end SizeDepth.GuessedPacking.Domain

/-!
# Supply both layout fields without computing either function

A valid packing of k(n) bits per word implies that the same data would
also fit if each word held w(n) input bits. This observation lets us apply
the same sublinearity calculation to the width and the packing.
-/

namespace SizeDepth.GuessedPacking.Domain
open Complexity Shared SizeDepth.GuessedPacking.Pair

variable {Good : List Bool → Prop}

theorem fullWidthFits {w k : ℕ → ℕ} (fits : RAM.InputFits w k) : RAM.InputFits w w := by
  intro n
  obtain ⟨pos,le,room⟩ := fits n
  exact ⟨pos.trans le, le_rfl, room.trans (Nat.mul_le_mul_right _ le)⟩

theorem oneStage_of_fixed {w k : ℕ → ℕ} {R : RAM} {c : ℝ}
    (fixedRed : FixedReductions Good) (hR : R.IsUniform) (fits : RAM.InputFits w k)
    (short : ExponentAtMost w 0)
    (decides : DecidesOn Good R w k (power c)) (hc : 1 ≤ c) : OneStage c := by
  intro i a b ha hb _ gap Y hY
  have positive : 0 < 3 / 4 * c := by linarith
  obtain ⟨q, aq, qb⟩ := exists_between ((lt_div_iff₀' positive).2 gap)
  obtain ⟨f, N, promised, reduces, fixed, hf⟩ := fixedRed a q ha aq Y hY
  have hq := ha.trans aq
  obtain ⟨Z,hZ,agree⟩ := atime_of_slots false i hR fits short decides hf hc hq.le hb
    ((lt_div_iff₀' positive).1 qb)
  refine ⟨Z,hZ,fun n => w (N n),fun n => k (N n),
    small_slot short (fullWidthFits fits) fixed hf (zero_lt_one.trans hq),
    small_slot short fits fixed hf (zero_lt_one.trans hq),
    0,fun x _ hw hk => (agree x (promised x) ?_ ?_).trans (reduces x)⟩
  · rw [fixed]
    exact hw
  · rw [fixed]
    exact hk

/-- The first simulation computes the complement, with the length of U(x)
not yet fixed. Its answer is used only on promised outputs with two correct layout fields. -/
theorem initial_simulation {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (pos : 0 < ε) (small : ε < 1 / 3) (hR : R.IsUniform)
    (fits : RAM.InputFits w k) (short : ExponentAtMost w 0)
    (decides : DecidesOn Good R w k (power (4 / 3 - ε))) :
    ∃ j : ℕ, ∃ Y ∈ ATIME (power ((1 + ε/4)^j)),
      ∀ x : TapeWord, Good (U x) → guess false 0 x = w (U x).length →
        guess false 1 x = k (U x).length → (x ∈ Y ↔ U x ∉ QBF) := by
  obtain ⟨m,slow⟩ := U_polytime.inTime
  obtain ⟨j,large⟩ := pow_unbounded_of_one_lt (m : ℝ) (by linarith : 1 < 1 + ε / 4)
  have fast := slow.mono ((((ExponentAtMost.id.pow m).mono (mul_one _).le).bigO_power large).comp List.length)
  have one : 1 ≤ (1 + ε / 4)^j := one_le_pow₀ (by linarith)
  have room : 3/4 * (4/3-ε) * (1 + ε/4)^j < (1 + ε/4)^j :=
    mul_lt_of_lt_one_left (zero_lt_one.trans_le one) (by linarith)
  exact ⟨j,atime_of_slots_not false 0 hR fits short decides fast (by linarith) one one room⟩

/-- The lower bound uses the processor only on promised inputs. The initial
simulation may give an arbitrary answer when U produces any other string. -/
theorem not_decides_of_fixed {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (fixedRed : FixedReductions Good) (pos : 0 < ε) (small : ε < 1 / 3)
    (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) :
    ¬ DecidesOn Good R w k (power (4 / 3 - ε)) := by
  intro decides
  have advance := oneStage_of_fixed fixedRed hR fits short decides (by linarith)
  obtain ⟨j,Y,hY,agree⟩ := initial_simulation pos small hR fits short decides
  -- The first pair is reserved. All later pairs start at index 2.
  obtain ⟨Z,hZ,m,lift⟩ := collapse pos advance j 1 Y hY
  have widened : Z ∈ ATIME (power (3/2)) :=
    ATIME_subset_of_bigO (.of_le fun n => power_le_power zero_lt_one (by norm_num : (1:ℝ) ≤ 3/2) n) hZ
  obtain ⟨f,N,promised,reduces,fixed,hf⟩ := fixedRed (3/2) (2 : ℕ) (by norm_num) (by norm_num) Z widened
  obtain ⟨d,c,agrees⟩ := prefix_agreement (f := f) (by simpa only [power_natCast] using hf)
  -- Only now do we know the right target length for the first two fields.
  -- Use the opposite answer when U agrees with f, and Y elsewhere.
  let D : Lang := {x | if U x = f x then f x ∉ QBF else x ∈ Y}
  have first : Pair.Stage 0 D Y := by
    refine ⟨fun n => w (N n),fun n => k (N n),
      small_slot short (fullWidthFits fits) fixed hf (by norm_num),
      small_slot short fits fixed hf (by norm_num),0,fun x _ hw hk => ?_⟩
    change x ∈ Y ↔ (if U x = f x then f x ∉ QBF else x ∈ Y)
    split
    · rename_i same
      have h := agree x
      rw [same,fixed] at h
      exact h (promised x) hw hk
    · exact Iff.rfl
  have tracked := lift D (append_pair (empty_tracks D) first)
  apply contradict_prefix tracked d c
  intro x large head
  change (if U x = f x then f x ∉ QBF else x ∈ Y) ↔ x ∉ Z
  rw [ite_eq_left (agrees x large head)]
  exact not_congr (reduces x)

#print axioms fullWidthFits
#print axioms oneStage_of_fixed
#print axioms initial_simulation
#print axioms not_decides_of_fixed
end SizeDepth.GuessedPacking.Domain
